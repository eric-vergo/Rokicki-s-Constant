#!/usr/bin/env python3
"""Certified finite mean and star discrepancy of the normalized errors of Rokicki's constant.

Notation. The odd primes are p_0 = 3, p_1 = 5, p_2 = 7, ... and the binary digits of rho are
d_j = [p_j == 3 (mod 4)], so rho = 0.d_0 d_1 d_2 ... in base two. The normalized errors are

    E_j = {2^j rho} = 0.d_j d_(j+1) d_(j+2) ...        (j = 0, 1, 2, ...; E_0 = rho).

The sample. With --cutoff X the sample is E_0, ..., E_(n-1) where n is the number of odd primes
p with 3 <= p < X (strict inequality; the prime 2 is never counted). Thus --cutoff 10^6 gives
n = 78497. With --primes n the sample is the first n errors directly. Point E_j "starts" at the
prime p_j. Every point, including the last ones, is read with its full set of successor digits:
the program reads K further primes beyond the sample, so the word of E_(n-1) and the word of
E_n (used by the mean) are complete.

Enclosures. Infinitely many primes lie in each class modulo 4, so no tail of rho is constant
and every E_j lies strictly inside its dyadic interval (w/2^K, (w+1)/2^K), where w is the integer
with binary digits d_j ... d_(j+K-1). All conclusions below are drawn from these open intervals
with exact integer arithmetic; floating point appears only in printed approximations.

The mean. With C_n the number of ones among d_0 ... d_(n-1), the telescoping identity
2 E_j = d_j + E_(j+1) gives n M_n = C_n + E_n - rho. The K-bit word of E_n (the prefix *after*
the sample) and the K-bit word of rho = E_0 (the prefix *before* it) enclose M_n in an open
interval of width 2 / (n 2^K). The comparison of M_n with 1/2 is certified when that interval
excludes 1/2.

The star discrepancy. D_n = sup over 0 <= t <= 1 of |#{j < n : E_j < t} / n - t|. The empirical
distribution function jumps at every sample point, and the supremum is the largest of the 2n
one-sided values at the jumps: the limit from the right  #{i : E_i <= E_j}/n - E_j  and the
value from the left  E_j - #{i : E_i < E_j}/n.  Points sharing a K-bit word w (a "group" with
c points, B points in lower groups) are bounded together: the largest right-limit value in the
group lies in ((B+c)/n - (w+1)/2^K, (B+c)/n - w/2^K) and the largest left value in
(w/2^K - B/n, (w+1)/2^K - B/n). Both sides of every jump are therefore enclosed, and D_n lies
strictly between the largest lower end and the largest upper end over all groups.

Two passes keep memory bounded. A first pass histograms the --coarse-bits prefixes (2^16 bins
by default). Bins whose upper ends cannot exceed the best lower end are excluded; a second pass
keeps the full --bits words only for points in the remaining bins.

Certification. The result is "certified" when one group side has a lower end at least the
upper end of every other group side and that group holds a single point E_j. Then D_n equals
E_j - r/n (left value, slope +2^j in rho) or (r+1)/n - E_j (right limit, slope -2^j), where
r = #{i : E_i < E_j} is the zero-based rank, and the winning enclosure is that of E_j. Otherwise
the enclosure is still valid and "certified" is false; increase --bits to separate candidates.
The reported "margin" is the winner's lower end minus the largest upper end of every other
group side, including the coarse bound on the excluded bins; "margin_refined" compares with the
refined group sides only.

The first mean below 1/2 (--first-mean-below-half). For each prefix n the sign of M_n - 1/2 is
the sign of (2 C_n - n) + 2 (E_n - rho). When |2 C_n - n| >= 2 the integer decides; otherwise
--lookahead bits of E_n and of rho are compared, adding bits up to --max-lookahead until the
sign is certified.

Usage:
    python3 scripts/error_discrepancy.py --cutoff 10^6 [--bits 64] [--coarse-bits 16] [--json]
    python3 scripts/error_discrepancy.py --primes 3 --json
    python3 scripts/error_discrepancy.py --first-mean-below-half [--limit 10^6] [--json]

Dependencies: Python 3 standard library only; primes come from the segmented sieve of
scripts/consecutive_primes.py.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
"""

import argparse
import importlib.util
import itertools
import json
import re
import sys
from collections import deque
from fractions import Fraction
from pathlib import Path

MAX_CUTOFF = 10 ** 13
MAX_BITS = 1024
MAX_COARSE_BITS = 24
MAX_RETAINED = 5 * 10 ** 6  # points kept in the second pass before giving up honestly
DECIMALS = 20


def _load_sieve():
    """The segmented sieve of scripts/consecutive_primes.py, loaded by path without writing a
    bytecode cache into the repository."""
    sys.dont_write_bytecode = True
    path = Path(__file__).resolve().parent / "consecutive_primes.py"
    spec = importlib.util.spec_from_file_location("_rokicki_consecutive_primes", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.primes_from


primes_from = _load_sieve()


# ---------------------------------------------------------------------------------------
# The digit stream
# ---------------------------------------------------------------------------------------


class Sample:
    """The sample E_0, ..., E_(n-1): either the odd primes below a cutoff or the first n."""

    def __init__(self, cutoff=None, primes=None):
        if (cutoff is None) == (primes is None):
            raise ValueError("give exactly one of cutoff and primes")
        self.cutoff, self.primes = cutoff, primes

    def streams(self):
        """(inside, beyond): iterators of the sample primes and of the primes after them."""
        if self.cutoff is not None:
            return primes_from(3, self.cutoff), primes_from(self.cutoff)
        g = primes_from(3)
        return itertools.islice(g, self.primes), g


def digit(p):
    return (p >> 1) & 1


def bits_to_int(bits):
    """The integer with the given binary digits, most significant first."""
    v = 0
    for b in bits:
        v = (v << 1) | b
    return v


# ---------------------------------------------------------------------------------------
# Pass one: coarse histogram, ones count and the mean
# ---------------------------------------------------------------------------------------


def coarse_pass(sample, cb, k):
    """Histogram of the cb-bit words of E_0..E_(n-1); also n, C_n, the last sample prime and
    the k-bit words of rho and of E_n."""
    mask = (1 << cb) - 1
    counts = [0] * (1 << cb)
    inside, beyond = sample.streams()
    w = n = ones = 0
    last = None
    for p in itertools.islice(inside, cb - 1):  # words not yet complete
        d = digit(p)
        w = ((w << 1) | d) & mask
        ones += d
        n += 1
        last = p
    for p in inside:  # every word completed here starts at j = n - cb + 1 >= 0
        d = (p >> 1) & 1
        w = ((w << 1) | d) & mask
        counts[w] += 1
        ones += d
        n += 1
        last = p
    if n == 0:
        raise ValueError("the sample is empty")
    extra = [digit(p) for p in itertools.islice(beyond, k)]
    for i, d in enumerate(extra[:cb - 1]):
        w = ((w << 1) | d) & mask
        if n + i >= cb - 1:  # this completes the word starting at n + i - cb + 1 >= 0
            counts[w] += 1
    rho_word = bits_to_int(digit(p) for p in itertools.islice(primes_from(3), k))
    after_word = bits_to_int(extra)
    assert sum(counts) == n
    return {"n": n, "ones": ones, "last": last, "counts": counts,
            "rho_word": rho_word, "after_word": after_word}


def mean_enclosure(n, ones, rho_word, after_word, k):
    """Open interval for M_n from n M_n = C_n + E_n - rho."""
    q = 1 << k
    lo = Fraction(ones * q + after_word - rho_word - 1, n * q)
    hi = Fraction(ones * q + after_word + 1 - rho_word, n * q)
    return lo, hi


# ---------------------------------------------------------------------------------------
# Group bounds (integers in units of 1 / (n 2^bits))
# ---------------------------------------------------------------------------------------


def group_sides(word, below, count, n, q):
    """[(lower, upper, side)] for the right limit and the left value of one group."""
    right_lo = (below + count) * q - (word + 1) * n
    left_lo = word * n - below * q
    return [(right_lo, right_lo + n, "right"), (left_lo, left_lo + n, "left")]


def coarse_bounds(counts, n, cb):
    """The best coarse lower end and, per nonempty bin, the larger of its two upper ends."""
    q = 1 << cb
    best_lo = None
    uppers = {}
    below = 0
    for a, c in enumerate(counts):
        if c:
            sides = group_sides(a, below, c, n, q)
            lo = max(s[0] for s in sides)
            best_lo = lo if best_lo is None else max(best_lo, lo)
            uppers[a] = max(s[1] for s in sides)
        below += c
    return best_lo, uppers


# ---------------------------------------------------------------------------------------
# Pass two: fine words in the retained bins
# ---------------------------------------------------------------------------------------


def fine_pass(sample, n, cb, k, keep):
    """{coarse bin: [(k-bit word, j, p_j)]} for the points whose coarse bin is kept."""
    mask = (1 << k) - 1
    shift = k - cb
    buckets = {a: [] for a in range(len(keep)) if keep[a]}
    inside, beyond = sample.streams()
    w = 0
    total = 0
    start = k - 1
    stream = itertools.chain(inside, itertools.islice(beyond, k - 1))
    recent = deque(maxlen=k)  # p_(idx - k + 1), ..., p_idx
    for idx, p in enumerate(stream):  # digit idx completes the word starting at idx - k + 1
        w = ((w << 1) | ((p >> 1) & 1)) & mask
        recent.append(p)
        if keep[w >> shift] and idx >= start:
            buckets[w >> shift].append((w, idx - start, recent[0]))
            total += 1
            if total > MAX_RETAINED:
                raise MemoryError(f"more than {MAX_RETAINED} points retained; "
                                  "raise --coarse-bits")
    assert idx - start == n - 1
    return buckets


# ---------------------------------------------------------------------------------------
# The discrepancy
# ---------------------------------------------------------------------------------------


def star_discrepancy(sample, k, cb):
    first = coarse_pass(sample, cb, k)
    n, counts = first["n"], first["counts"]
    coarse_lo, uppers = coarse_bounds(counts, n, cb)
    keep = bytearray(1 << cb)
    for a, up in uppers.items():
        if up > coarse_lo:
            keep[a] = 1
    buckets = fine_pass(sample, n, cb, k, keep)
    q = 1 << k
    scale = 1 << (k - cb)
    # Everything outside the kept bins stays below this bound (fine units).
    excluded_hi = max((up for a, up in uppers.items() if not keep[a]), default=None)
    excluded_hi = None if excluded_hi is None else excluded_hi * scale
    cand = []  # (lower, upper, side, word, below, count, j or None)
    below_coarse = 0
    for a, c in enumerate(counts):
        if keep[a]:
            items = sorted(buckets[a])
            assert len(items) == c, "fine pass disagrees with the coarse histogram"
            below = below_coarse
            for word, grp in itertools.groupby(items, key=lambda t: t[0]):
                grp = list(grp)
                point = grp[0][1:] if len(grp) == 1 else None  # (j, p_j) of a single point
                for g_lo, g_hi, side in group_sides(word, below, len(grp), n, q):
                    cand.append((g_lo, g_hi, side, word, below, len(grp), point))
                below += len(grp)
        below_coarse += c
    cand.sort(key=lambda t: (t[0], t[1]), reverse=True)
    lo = cand[0][0]
    assert lo >= coarse_lo * scale
    hi = max(t[1] for t in cand)
    if excluded_hi is not None:
        hi = max(hi, excluded_hi)
    win = cand[0]
    rivals = [t[1] for t in cand[1:]]
    refined_runner_up = max(rivals, default=None)
    if excluded_hi is not None:
        rivals.append(excluded_hi)
    runner_up = max(rivals, default=None)
    separated = runner_up is None or win[0] >= runner_up
    certified = separated and win[6] is not None
    out = {
        "n": n, "ones": first["ones"], "last_prime": first["last"],
        "bits": k, "coarse_bits": cb,
        "coarse_bins": sum(1 for c in counts if c), "retained_bins": sum(keep),
        "retained_points": sum(len(v) for v in buckets.values()),
        "lower": Fraction(lo, n * q), "upper": Fraction(hi, n * q),
        "certified": certified,
        "separated": separated,
        "margin": None if runner_up is None else Fraction(win[0] - runner_up, n * q),
        "margin_refined": (None if refined_runner_up is None
                           else Fraction(win[0] - refined_runner_up, n * q)),
        "leader": {"side": win[2], "word": win[3], "below": win[4], "group_size": win[5],
                   "index": None if win[6] is None else win[6][0]},
        "mean": mean_enclosure(n, first["ones"], first["rho_word"], first["after_word"], k),
        "counts": counts,
    }
    if certified:
        out["winner"] = winner_record(win, n)
        out["lower"], out["upper"] = Fraction(win[0], n * q), Fraction(win[1], n * q)
    return out


def winner_record(win, n):
    _, _, side, word, below, _, (j, p) = win
    r = below  # zero-based rank of the single point of its group
    if side == "left":
        formula = f"D = E_{j} - {r}/{n}"
        slope = "+"
    else:
        formula = f"D = {r + 1}/{n} - E_{j}"
        slope = "-"
    return {"index": j, "first_prime": p, "rank0": r, "rank1": r + 1, "side": side,
            "slope_sign": slope, "word": word, "formula": formula}


# ---------------------------------------------------------------------------------------
# First mean below one half
# ---------------------------------------------------------------------------------------


def first_mean_below_half(limit, lookahead, max_lookahead):
    """Scan prefixes n = 1, 2, ... (n <= limit) for the first certified M_n < 1/2."""
    gen = primes_from(3)
    ahead = deque(itertools.islice(gen, max_lookahead))  # p_n, ..., p_(n + max - 1)
    rho = [digit(p) for p in ahead]
    ones = n = used = 0
    near = []  # earlier prefixes whose sign needed lookahead bits
    while n < limit:
        p = ahead.popleft()  # p_(n-1) after the increment below: the last prime of the prefix
        ahead.append(next(gen))
        n += 1
        ones += digit(p)
        lead = 2 * ones - n
        sign, bits = (1 if lead > 0 else -1), 0
        if abs(lead) <= 1:
            sign = None
            nxt = [digit(q) for q in ahead]
            for L in range(lookahead, max_lookahead + 1):
                v, w = bits_to_int(nxt[:L]), bits_to_int(rho[:L])
                if lead * (1 << L) + 2 * (v - w - 1) >= 0:
                    sign, bits = 1, L
                    break
                if lead * (1 << L) + 2 * (v - w + 1) <= 0:
                    sign, bits = -1, L
                    break
            if sign is None:
                return {"status": "undetermined", "n": n, "prime": p, "lead": lead,
                        "max_lookahead": max_lookahead, "near": near}
            used = max(used, bits)
            entry = {"n": n, "prime": p, "lead": lead,
                     "next_word": bits_to_int(nxt[:lookahead]), "bits": bits}
            if sign < 0:
                return dict(status="found", lookahead=lookahead,
                            rho_word=bits_to_int(rho[:lookahead]), max_bits_used=used,
                            near=near, **entry)
            near.append(entry)
        elif sign < 0:
            return {"status": "found", "n": n, "prime": p, "lead": lead, "bits": 0,
                    "next_word": None, "lookahead": lookahead,
                    "rho_word": bits_to_int(rho[:lookahead]), "max_bits_used": used,
                    "near": near}
    return {"status": "none", "limit": limit, "lookahead": lookahead, "max_bits_used": used,
            "near": near}


# ---------------------------------------------------------------------------------------
# Output
# ---------------------------------------------------------------------------------------


def floor_decimal(x, places=DECIMALS):
    s = (x.numerator * 10 ** places) // x.denominator
    return f"{s // 10 ** places}.{s % 10 ** places:0{places}d}"


def ceil_decimal(x, places=DECIMALS):
    s = -((-x.numerator * 10 ** places) // x.denominator)
    return f"{s // 10 ** places}.{s % 10 ** places:0{places}d}"


def frac(x):
    return f"{x.numerator}/{x.denominator}"


def histogram(counts, cb, bits):
    if bits > cb:
        raise ValueError("--histogram cannot exceed --coarse-bits")
    shift = cb - bits
    out = [0] * (1 << bits)
    for a, c in enumerate(counts):
        out[a >> shift] += c
    return out


def report(res, hist_bits):
    mlo, mhi = res["mean"]
    if mlo > Fraction(1, 2):
        half = "above"
    elif mhi < Fraction(1, 2):
        half = "below"
    else:
        half = "undetermined"
    out = {
        "n": res["n"], "ones": res["ones"], "last_prime": res["last_prime"],
        "bits": res["bits"], "coarse_bits": res["coarse_bits"],
        "mean": {"lower": frac(mlo), "upper": frac(mhi), "lower_decimal": floor_decimal(mlo),
                 "upper_decimal": ceil_decimal(mhi), "vs_half": half},
        "discrepancy": {
            "lower": frac(res["lower"]), "upper": frac(res["upper"]),
            "lower_decimal": floor_decimal(res["lower"]),
            "upper_decimal": ceil_decimal(res["upper"]),
            "certified": res["certified"], "separated": res["separated"],
            "margin": None if res["margin"] is None else frac(res["margin"]),
            "margin_float": None if res["margin"] is None else float(res["margin"]),
            "margin_refined": (None if res["margin_refined"] is None
                               else frac(res["margin_refined"])),
            "leader": res["leader"],
            "winner": res.get("winner"),
            "coarse_bins": res["coarse_bins"], "retained_bins": res["retained_bins"],
            "retained_points": res["retained_points"],
        },
    }
    if hist_bits is not None:
        out["histogram"] = histogram(res["counts"], res["coarse_bits"], hist_bits)
    return out


def print_text(out):
    m, dd = out["mean"], out["discrepancy"]
    print(f"sample: n = {out['n']} odd primes, last {out['last_prime']}; "
          f"{out['ones']} are 3 mod 4")
    print(f"mean M_n ({out['bits']} bits each side): {m['lower_decimal']} < M_n < "
          f"{m['upper_decimal']}  ({m['vs_half']} 1/2)")
    print(f"  exact: {m['lower']} < M_n < {m['upper']}")
    print(f"star discrepancy D_n ({out['bits']} bits, {out['coarse_bits']}-bit coarse bins, "
          f"{dd['retained_bins']} of {dd['coarse_bins']} bins and {dd['retained_points']} points "
          "refined):")
    print(f"  {dd['lower_decimal']} < D_n < {dd['upper_decimal']}")
    print(f"  exact: {dd['lower']} < D_n < {dd['upper']}")
    if dd["certified"]:
        w = dd["winner"]
        print(f"  certified: {w['formula']} (index j = {w['index']}, first prime "
              f"{w['first_prime']}, rank {w['rank1']} counted from 1, slope {w['slope_sign']}2^j, "
              f"{out['bits']}-bit word {w['word']}); margin {dd['margin_float']:.3e}")
    else:
        why = ("the leading candidate is not separated from the others"
               if not dd["separated"] else
               f"the leading group holds {dd['leader']['group_size']} points")
        print(f"  not certified: {why}; the enclosure above is still valid")
    if "histogram" in out:
        print("histogram:", " ".join(map(str, out["histogram"])))


def print_half(out):
    if out["status"] == "found":
        print(f"first mean below 1/2: n = {out['n']} (after the odd prime {out['prime']}), "
              f"lead 2C_n - n = {out['lead']}, next {out['lookahead']} bits = {out['next_word']} "
              f"(rho starts with {out['rho_word']}); at most {out['max_bits_used']} bits needed")
    elif out["status"] == "none":
        print(f"no mean below 1/2 for n <= {out['limit']}")
    else:
        print(f"undetermined at n = {out['n']} with {out['max_lookahead']} bits")
    zeros = [e for e in out["near"] if e["lead"] == 0]
    ones = [e for e in out["near"] if e["lead"] == 1]
    print(f"earlier prefixes with lead 1: {len(ones)}; with lead 0: {len(zeros)} at "
          + ", ".join(f"n={e['n']} (next bits {e['next_word']})" for e in zeros))


# ---------------------------------------------------------------------------------------
# Command line
# ---------------------------------------------------------------------------------------


def parse_number(text):
    text = text.strip().replace("_", "")
    m = re.fullmatch(r"(\d+)\^(\d+)", text) or re.fullmatch(r"(\d+)e(\d+)", text)
    if m:
        a, b = int(m.group(1)), int(m.group(2))
        if b > 40:
            raise argparse.ArgumentTypeError(f"exponent too large: {text}")
        return a ** b if "^" in text else a * 10 ** b
    if re.fullmatch(r"\d+", text):
        return int(text)
    raise argparse.ArgumentTypeError(f"not a nonnegative integer: {text!r}")


def build_parser():
    ap = argparse.ArgumentParser(
        description="Certified finite mean and star discrepancy of {2^j rho}.")
    src = ap.add_mutually_exclusive_group()
    src.add_argument("--cutoff", type=parse_number,
                     help="sample the odd primes p with 3 <= p < CUTOFF (e.g. 10^6)")
    src.add_argument("--primes", type=parse_number, help="sample the first N odd primes")
    src.add_argument("--first-mean-below-half", action="store_true",
                     help="find the first prefix n with M_n < 1/2")
    ap.add_argument("--bits", type=int, default=64, help="fine word length K (default 64)")
    ap.add_argument("--coarse-bits", type=int, default=16,
                    help="coarse histogram word length (default 16)")
    ap.add_argument("--histogram", type=int, metavar="B",
                    help="also print the counts of the B-bit words (B <= coarse bits)")
    ap.add_argument("--limit", type=parse_number, default=10 ** 6,
                    help="largest prefix scanned by --first-mean-below-half")
    ap.add_argument("--lookahead", type=int, default=3,
                    help="initial lookahead bits for --first-mean-below-half (default 3)")
    ap.add_argument("--max-lookahead", type=int, default=64,
                    help="largest lookahead for --first-mean-below-half (default 64)")
    ap.add_argument("--json", action="store_true", help="print JSON")
    return ap


def main(argv=None):
    ap = build_parser()
    args = ap.parse_args(argv)
    if args.first_mean_below_half:
        if not 1 <= args.lookahead <= args.max_lookahead <= MAX_BITS:
            ap.error("need 1 <= --lookahead <= --max-lookahead <= %d" % MAX_BITS)
        if args.limit < 1:
            ap.error("--limit must be positive")
        out = first_mean_below_half(args.limit, args.lookahead, args.max_lookahead)
        print(json.dumps(out)) if args.json else print_half(out)
        return 0
    if args.cutoff is None and args.primes is None:
        ap.error("give --cutoff, --primes or --first-mean-below-half")
    if not 1 <= args.coarse_bits <= MAX_COARSE_BITS:
        ap.error(f"--coarse-bits must be between 1 and {MAX_COARSE_BITS}")
    if not args.coarse_bits <= args.bits <= MAX_BITS:
        ap.error(f"--bits must be between --coarse-bits and {MAX_BITS}")
    if args.histogram is not None and not 0 <= args.histogram <= args.coarse_bits:
        ap.error("--histogram must be between 0 and --coarse-bits")
    if args.cutoff is not None:
        if not 4 <= args.cutoff <= MAX_CUTOFF:
            ap.error(f"--cutoff must be between 4 and {MAX_CUTOFF} (at least one odd prime)")
        sample = Sample(cutoff=args.cutoff)
    else:
        if not 1 <= args.primes <= MAX_CUTOFF // 10:
            ap.error("--primes must be positive")
        sample = Sample(primes=args.primes)
    res = star_discrepancy(sample, args.bits, args.coarse_bits)
    out = report(res, args.histogram)
    print(json.dumps(out)) if args.json else print_text(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
