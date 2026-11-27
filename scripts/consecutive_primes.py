#!/usr/bin/env python3
"""Residue patterns of consecutive primes over disjoint ranges (segmented sieve).

All counts are exact integers from a segmented sieve of Eratosthenes. Only the columns
labelled "LO-S" are heuristic: they are the first-order predictions of the
Lemke Oliver-Soundararajan conjecture, described at the end of this docstring.

Labels. Fix a modulus q and a labelling of the units mod q (--classes):

    residue          p mod q                                   (any q >= 2)
    quadratic        Legendre symbol (p/q) = +1 or -1          (q an odd prime)
    quartic          quartic residue symbol, written 1, i, -1, -i, normalised by the
                     least primitive root g mod q: (g/q)_4 = i  (q a prime, q = 1 mod 4)
    quartic-residue  "res" if p is a fourth power mod q, else "non"  (q prime, q = 1 mod 4)
    --partition      an explicit partition of the units, e.g. "1,4|2,3"

Primes dividing q are not labelled. They are reported as "ramified" by `count` and are
skipped everywhere else, so "consecutive primes" means consecutive primes coprime to q.
For q = 4 the label sequence is the binary digit sequence of Rokicki's constant (3 = digit 1).

Ranges. Each --range LO:HI is a half-open interval [LO, HI). By default an r-tuple, a run,
or an error sample belongs to the range containing its *first* prime, and the sieve looks
past HI (and, for runs, before LO) as needed. Hence the counts over disjoint ranges that
tile an interval add up exactly to the counts over that interval, and the "total" block is
their sum. With --whole (transitions, words, errors) a tuple is counted only when *all* its
primes lie in [LO, HI); tuples straddling a range boundary are then counted nowhere. For
example, transitions over 0:10^6 counts 78,497 pairs (one per odd prime below 10^6, the
last pair ending at 1,000,003), and with --whole it counts the 78,496 pairs of consecutive
odd primes both below 10^6. Numbers may be written as 1000000, 1_000_000, 1e6 or 10^6.

Subcommands:

    count        number of primes in each label class
    transitions  counts of consecutive label pairs (a, b), as a matrix, with LO-S predictions
    words        counts of label words of length --length, with LO-S predictions
    runs         histogram of maximal runs of equal labels, per label, and the longest runs
    errors       histogram of the normalised errors of Rokicki's constant (q = 4 only)

Normalised errors (errors). Write 3 = p'_1 < p'_2 = 5 < p'_3 = 7 < ... for the odd primes,
b_j = 1 if p'_j = 3 (mod 4) and 0 otherwise, so that rho = sum_{j>=1} b_j 2^-j. For N >= 0
let S_N = sum_{j<=N} b_j 2^-j be the N-bit truncation and

    E_N = 2^N (rho - S_N) = 0.b_{N+1} b_{N+2} ...   (binary),

the binary shift of rho by N places. E_N lies strictly between 0 and 1 (both classes mod 4
contain infinitely many primes), and for --bits k the bin index floor(2^k E_N) is exactly
the k-bit integer b_{N+1} ... b_{N+k}, read off the next k odd primes after the first N.
The sample E_N is attributed to its starting prime p'_{N+1}: a range [LO, HI) samples every
N with LO <= p'_{N+1} < HI (with --whole, also p'_{N+k} < HI). So N is the number of odd
primes below the starting prime, and range 0:HI starts at N = 0, E_0 = rho. Bin i counts
the samples with E_N in the half-open interval [i / 2^k, (i + 1) / 2^k). The counts come
from the same word count as `words --mod 4 --length k`.

LO-S first-order prediction. Lemke Oliver and Soundararajan (Unexpected biases in the
distribution of consecutive primes, Proc. Natl. Acad. Sci. USA 113 (2016), E4446-E4454,
Main Conjecture, arXiv:1603.03720) predict that for residues a = (a_1, ..., a_r) mod q, the number of
consecutive primes p_n < ... < p_{n+r-1} with p_n <= x and p_{n+i-1} = a_i mod q is

    li(x) / phi(q)^r * (1 + c1(q; a) loglog x / log x + c2(q; a) / log x + O((log x)^(-7/4))),
    c1(q; a) = (phi(q) / 2) * ((r - 1) / phi(q) - #{1 <= i < r : a_i = a_{i+1}}).

Here c1 is summed over all residue tuples that map to a label word (an aggregation, e.g.
quadratic: {1, 4} and {2, 3} mod 5), giving exact rational coefficients

    share = #tuples / phi(q)^r,    c1 share = sum c1(q; a) / phi(q)^r,

and the predicted count over a range is N * (share + c1 share * l), where N is the observed
number of r-tuples whose first prime lies in the range and l is the mean of loglog p / log p
over those first primes. Normalising by the observed N instead of li(x) is legitimate at
first order because the c1 shares sum to zero. The second-order term c2 is OMITTED; it is
only a factor loglog x smaller than the c1 term, so the first-order prediction is a rough
guide, not a fit.

Usage:
    python3 scripts/consecutive_primes.py SUBCOMMAND [--range LO:HI ...] [--mod Q]
            [--classes NAME | --partition SPEC] [--length L] [--plus A --minus B]
            [--bits K] [--whole] [--json]

Examples:
    python3 scripts/consecutive_primes.py count --range 0:10^6
    python3 scripts/consecutive_primes.py transitions --mod 4 --range 0:10^6
    python3 scripts/consecutive_primes.py transitions --mod 5 --classes quadratic
    python3 scripts/consecutive_primes.py words --mod 5 --classes quartic --length 3
    python3 scripts/consecutive_primes.py runs --range 0:10^6 --range 10^6:2*10^6
    python3 scripts/consecutive_primes.py errors --range 0:10^6 --bits 4
    python3 scripts/consecutive_primes.py transitions --range 0:10^6 --whole

Dependencies: Python 3 standard library only. Output is deterministic.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
"""

import argparse
import itertools
import json
import math
import re
import sys
from collections import Counter
from fractions import Fraction

DEFAULT_SEGMENT = 1 << 18
MAX_BOUND = 10 ** 13  # largest accepted range end; base primes stay below 3.2 * 10^6
MAX_WORD_LENGTH = 24
MAX_WORDS_SHOWN = 4096

# ---------------------------------------------------------------------------------------
# Sieve
# ---------------------------------------------------------------------------------------


def small_primes(n):
    """All primes <= n (plain sieve of Eratosthenes)."""
    if n < 2:
        return []
    flags = bytearray(b"\x01") * (n + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if flags[p]:
            flags[p * p::p] = bytes(len(range(p * p, n + 1, p)))
    return list(itertools.compress(range(n + 1), flags))


def sieve_segment(a, b, base):
    """The primes in [a, b), given every prime <= sqrt(b - 1) in increasing order."""
    flags = bytearray(b"\x01") * (b - a)
    for i in range(a, min(b, 2)):
        flags[i - a] = 0
    for p in base:
        if p * p >= b:
            break
        start = max(p * p, -(-a // p) * p)  # first multiple of p in [a, b), at least p^2
        if start < b:
            flags[start - a::p] = bytes(len(range(start - a, b - a, p)))
    return itertools.compress(range(a, b), flags)


def primes_from(start, stop=None, segment=DEFAULT_SEGMENT):
    """The primes p with start <= p (< stop, if given), in increasing order."""
    a = max(start, 0)
    base, base_limit = [], 1
    while stop is None or a < stop:
        b = a + segment if stop is None else min(a + segment, stop)
        need = math.isqrt(b - 1) if b > 1 else 0
        if need > base_limit:
            base_limit = max(need, 2 * base_limit)
            base = small_primes(base_limit)
        yield from sieve_segment(a, b, base)
        a = b


def previous_prime(n, keep, segment=DEFAULT_SEGMENT):
    """The largest prime p < n with keep(p), or None."""
    width = 64
    hi = n
    while hi > 2:
        lo = max(0, hi - width)
        found = [p for p in primes_from(lo, hi, segment) if keep(p)]
        if found:
            return found[-1]
        hi, width = lo, 2 * width
    return None


# ---------------------------------------------------------------------------------------
# Labellings
# ---------------------------------------------------------------------------------------


class Labelling:
    """A map from the units mod q to labels; label_of(p) is None when p divides q."""

    def __init__(self, q, name, table, order):
        self.q = q
        self.name = name
        self.table = table  # residue -> label, for every unit mod q
        self.labels = order  # labels in display order
        self.classes = {lab: sorted(a for a, b in table.items() if b == lab) for lab in order}
        self.phi = len(table)

    def label_of(self, p):
        return self.table.get(p % self.q)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def least_primitive_root(q):
    """Least primitive root of the prime q."""
    factors = {f for f in small_primes(q) if (q - 1) % f == 0}
    return next(g for g in range(2, q)
                if all(pow(g, (q - 1) // f, q) != 1 for f in factors))


def make_labelling(q, classes, partition):
    units = [a for a in range(q) if math.gcd(a, q) == 1]
    if partition is not None:
        groups = [g.strip() for g in partition.split("|")]
        table = {}
        for g in groups:
            if not re.fullmatch(r"\d+(,\d+)*", g):
                raise ValueError(f"bad partition group {g!r}; expected e.g. 1,4|2,3")
            for a in (int(x) for x in g.split(",")):
                if a not in units:
                    raise ValueError(f"{a} is not a unit mod {q}")
                if a in table:
                    raise ValueError(f"{a} appears twice in the partition")
                table[a] = g
        if set(table) != set(units):
            missing = sorted(set(units) - set(table))
            raise ValueError(f"partition misses the units {missing}")
        return Labelling(q, "partition " + partition, table, groups)
    if classes == "residue":
        return Labelling(q, "residue", {a: str(a) for a in units}, [str(a) for a in units])
    if not is_prime(q) or q == 2:
        raise ValueError(f"--classes {classes} needs an odd prime modulus")
    if classes == "quadratic":
        table = {a: "+1" if pow(a, (q - 1) // 2, q) == 1 else "-1" for a in units}
        return Labelling(q, classes, table, ["+1", "-1"])
    if q % 4 != 1:
        raise ValueError(f"--classes {classes} needs a prime modulus q = 1 (mod 4)")
    if classes == "quartic":
        g = least_primitive_root(q)
        names = ["1", "i", "-1", "-i"]
        index = {pow(g, k * (q - 1) // 4, q): names[k] for k in range(4)}
        table = {a: index[pow(a, (q - 1) // 4, q)] for a in units}
        return Labelling(q, f"quartic (least primitive root {g} has symbol i)", table, names)
    if classes == "quartic-residue":
        table = {a: "res" if pow(a, (q - 1) // 4, q) == 1 else "non" for a in units}
        return Labelling(q, classes, table, ["res", "non"])
    raise ValueError(f"unknown classes {classes!r}")


# ---------------------------------------------------------------------------------------
# Lemke Oliver-Soundararajan first-order prediction
# ---------------------------------------------------------------------------------------


def los_coefficients(word, lab):
    """(share, c1 share) of a label word, as exact Fractions (see the module docstring).

    Dynamic programming over positions: for each last residue a, the number of residue
    tuples ending in a that map to the word so far, and their total number of equal
    adjacent pairs."""
    r = len(word)
    count = {a: 1 for a in lab.classes[word[0]]}
    equal = {a: 0 for a in lab.classes[word[0]]}
    for w in word[1:]:
        total_count, total_equal = sum(count.values()), sum(equal.values())
        count, equal = ({a: total_count for a in lab.classes[w]},
                        {a: total_equal + count.get(a, 0) for a in lab.classes[w]})
    n, e = sum(count.values()), sum(equal.values())
    scale = Fraction(1, lab.phi ** r)
    c1_sum = Fraction((r - 1) * n - lab.phi * e, 2)
    return n * scale, c1_sum * scale


def loglog_over_log(p):
    lp = math.log(p)
    return math.log(lp) / lp


# ---------------------------------------------------------------------------------------
# Experiments (each returns a JSON-ready dict for one range)
# ---------------------------------------------------------------------------------------


def labelled_primes(lab, start, segment):
    """(p, label) for the primes p >= start coprime to q."""
    for p in primes_from(start, None, segment):
        x = lab.label_of(p)
        if x is not None:
            yield p, x


def run_count(lab, lo, hi, args):
    counts = Counter()
    ramified = 0
    total = 0
    for p in primes_from(lo, hi, args.segment_size):
        total += 1
        x = lab.label_of(p)
        if x is None:
            ramified += 1
        else:
            counts[x] += 1
    return {"primes": total, "ramified": ramified,
            "counts": {x: counts[x] for x in lab.labels}}


def word_counts(lab, lo, hi, length, segment, whole=False):
    """Counter of label words of the given length starting at a labelled prime in [lo, hi)
    (and, if whole, ending below hi), the number of such words, and the sum of
    loglog p / log p over their first primes."""
    counts = Counter()
    weights = []
    window = []
    for p, x in labelled_primes(lab, lo, segment):
        window.append((p, x))
        if len(window) < length:
            continue
        first = window[0][0]
        if (window[-1][0] if whole else first) >= hi:
            break
        counts[tuple(y for _, y in window)] += 1
        weights.append(loglog_over_log(first))
        window.pop(0)
    return counts, len(weights), math.fsum(weights)


def predictions(lab, words, n, weight_sum):
    rows = []
    mean_l = weight_sum / n if n else 0.0
    for w, observed in words:
        share, c1 = los_coefficients(w, lab)
        pred = n * (float(share) + float(c1) * mean_l)
        rows.append({"word": list(w), "observed": observed,
                     "uniform_share": str(share), "c1_share": str(c1),
                     "predicted_first_order": round(pred, 3),
                     "observed_minus_predicted": round(observed - pred, 3)})
    return rows


def run_words(lab, lo, hi, args, length):
    counts, n, wsum = word_counts(lab, lo, hi, length, args.segment_size, args.whole)
    words = [(w, counts[w]) for w in itertools.product(lab.labels, repeat=length)]
    return {"tuples": n, "loglog_over_log_sum": wsum,
            "mean_loglog_over_log": wsum / n if n else None,
            "words": predictions(lab, words, n, wsum)}


def run_runs(lab, lo, hi, args):
    hist = {x: Counter() for x in lab.labels}
    longest = {x: None for x in lab.labels}
    before = previous_prime(lo, lambda p: lab.label_of(p) is not None, args.segment_size)
    prev_label = lab.label_of(before) if before is not None else None
    cur, cur_start, cur_end, cur_len, counted = None, None, None, 0, False

    def close():
        if counted:
            hist[cur][cur_len] += 1
            best = longest[cur]
            if best is None or cur_len > best["length"]:
                longest[cur] = {"length": cur_len, "first_prime": cur_start,
                                "last_prime": cur_end}

    for p, x in labelled_primes(lab, lo, args.segment_size):
        if x == cur:
            cur_len += 1
            cur_end = p
            continue
        if cur is not None:
            close()
        if p >= hi:
            break
        # A run belongs to this range iff its first prime does; the run at lo began
        # earlier when the previous labelled prime carries the same label.
        counted = not (cur is None and x == prev_label)
        cur, cur_start, cur_end, cur_len = x, p, p, 1
    return {"histogram": {x: {str(k): v for k, v in sorted(hist[x].items())}
                          for x in lab.labels},
            "runs": {x: sum(hist[x].values()) for x in lab.labels},
            "longest": longest}


def run_errors(lab, lo, hi, args):
    """Counts of the bins floor(2^k E_N) over the samples of the range (see the docstring);
    bin i is the k-bit word of the next k labels, with label "1" read as 0 and "3" as 1."""
    k = args.length
    counts, n, _ = word_counts(lab, lo, hi, k, args.segment_size, args.whole)
    bit = {"1": "0", "3": "1"}
    hist = Counter()
    for w, c in counts.items():
        hist[int("".join(bit[x] for x in w), 2)] += c
    return {"samples": n, "bins": [[i, hist[i]] for i in range(2 ** k)]}


# ---------------------------------------------------------------------------------------
# Totals over disjoint ranges
# ---------------------------------------------------------------------------------------


def add_counters(dicts):
    out = Counter()
    for d in dicts:
        out.update(d)
    return out


def total_block(command, lab, results, args):
    if command == "count":
        return {"primes": sum(r["primes"] for r in results),
                "ramified": sum(r["ramified"] for r in results),
                "counts": {x: sum(r["counts"][x] for r in results) for x in lab.labels}}
    if command in ("transitions", "words"):
        n = sum(r["tuples"] for r in results)
        wsum = math.fsum(r["loglog_over_log_sum"] for r in results)
        obs = add_counters({tuple(w["word"]): w["observed"] for w in r["words"]}
                           for r in results)
        words = [(w, obs[w]) for w in itertools.product(lab.labels, repeat=args.length)]
        return {"tuples": n, "loglog_over_log_sum": wsum,
                "mean_loglog_over_log": wsum / n if n else None,
                "words": predictions(lab, words, n, wsum)}
    if command == "runs":
        longest = {}
        for x in lab.labels:
            cands = [r["longest"][x] for r in results if r["longest"][x] is not None]
            longest[x] = max(cands, key=lambda c: (c["length"], -c["first_prime"]),
                             default=None)
        hist = {x: dict(sorted(add_counters(r["histogram"][x] for r in results).items(),
                               key=lambda kv: int(kv[0])))
                for x in lab.labels}
        return {"histogram": hist,
                "runs": {x: sum(r["runs"][x] for r in results) for x in lab.labels},
                "longest": longest}
    if command == "errors":
        hist = add_counters(dict(r["bins"]) for r in results)
        return {"samples": sum(r["samples"] for r in results),
                "bins": [[i, hist[i]] for i in range(2 ** args.length)]}
    raise AssertionError(command)


# ---------------------------------------------------------------------------------------
# Text output
# ---------------------------------------------------------------------------------------


def print_block(command, lab, block, args):
    if command == "count":
        print(f"primes: {block['primes']} (ramified, dividing {lab.q}: {block['ramified']})\n")
        print("| label | residues | primes |")
        print("|---|---|---|")
        for x in lab.labels:
            res = ",".join(map(str, lab.classes[x]))
            print(f"| {x} | {res} | {block['counts'][x]} |")
    elif command in ("transitions", "words"):
        mean_l = block["mean_loglog_over_log"]
        ml = f"{mean_l:.6f}" if mean_l is not None else "n/a"
        print(f"{block['tuples']} consecutive {args.length}-tuples; mean loglog p / log p "
              f"over first primes = {ml}\n")
        if command == "transitions":
            obs = {tuple(w["word"]): w["observed"] for w in block["words"]}
            print("Observed counts (row = label of p, column = label of the next prime):\n")
            print("| from \\ to | " + " | ".join(lab.labels) + " |")
            print("|---|" + "---|" * len(lab.labels))
            for a in lab.labels:
                print(f"| {a} | " + " | ".join(str(obs[(a, b)]) for b in lab.labels) + " |")
            print()
        print("| word | observed | share | c1 share | LO-S first order | observed - LO-S |")
        print("|---|---|---|---|---|---|")
        for w in block["words"][:MAX_WORDS_SHOWN]:
            print(f"| {' '.join(w['word'])} | {w['observed']} | {w['uniform_share']} | "
                  f"{w['c1_share']} | {w['predicted_first_order']:.1f} | "
                  f"{w['observed_minus_predicted']:+.1f} |")
        if len(block["words"]) > MAX_WORDS_SHOWN:
            print(f"\n({len(block['words']) - MAX_WORDS_SHOWN} more words in --json output)")
    elif command == "runs":
        print("| label | maximal runs | longest | first prime | last prime |")
        print("|---|---|---|---|---|")
        for x in lab.labels:
            b = block["longest"][x]
            if b is None:
                print(f"| {x} | 0 | - | - | - |")
            else:
                print(f"| {x} | {block['runs'][x]} | {b['length']} | {b['first_prime']} | "
                      f"{b['last_prime']} |")
        lengths = sorted({int(k) for x in lab.labels for k in block["histogram"][x]})
        print("\nRun length histogram:\n")
        print("| length | " + " | ".join(lab.labels) + " |")
        print("|---|" + "---|" * len(lab.labels))
        for k in lengths:
            print(f"| {k} | " + " | ".join(str(block["histogram"][x].get(str(k), 0))
                                           for x in lab.labels) + " |")
    elif command == "errors":
        k = args.length
        print(f"{block['samples']} samples E_N; bin i is [i/2^{k}, (i+1)/2^{k})\n")
        print("| i | next bits | samples |")
        print("|---|---|---|")
        for i, c in block["bins"][:MAX_WORDS_SHOWN]:
            print(f"| {i} | {i:0{k}b} | {c} |")
        if len(block["bins"]) > MAX_WORDS_SHOWN:
            print(f"\n({len(block['bins']) - MAX_WORDS_SHOWN} more bins in --json output)")


NOTE = ("LO-S = first-order Lemke Oliver-Soundararajan prediction (PNAS 2016, Main "
        "Conjecture), aggregated over the residues in each label; normalised to the observed number "
        "of tuples N: N * (share + c1 share * mean loglog p / log p). The second-order c2 "
        "term is omitted (it is smaller only by a factor loglog x).")

ERRORS_NOTE = ("E_N = 2^N (rho - S_N), where S_N = sum_{j<=N} b_j 2^-j and b_j = 1 iff the "
               "j-th odd prime is 3 mod 4. Sample E_N belongs to the range holding its "
               "starting prime, the (N+1)-th odd prime (N = number of odd primes below it). "
               "Bin i is the half-open interval [i/2^k, (i+1)/2^k); floor(2^k E_N) = i "
               "exactly when the next k bits b_(N+1)..b_(N+k), read in binary, equal i.")


# ---------------------------------------------------------------------------------------
# Command line
# ---------------------------------------------------------------------------------------


def parse_number(text):
    """A non-negative integer written as 123, 1_000, 1e6, 10^6 or a product such as 2*10^6."""
    s = text.replace("_", "").strip()
    value = 1
    for factor in s.split("*"):
        m = re.fullmatch(r"(\d+)(?:(e|\^)(\d+))?", factor.strip())
        if not m:
            raise argparse.ArgumentTypeError(f"not a non-negative integer: {text!r}")
        base, op, exp = m.groups()
        if exp is not None and int(exp) > 30:
            raise argparse.ArgumentTypeError(f"exponent too large: {text!r}")
        if op == "e":
            value *= int(base) * 10 ** int(exp)
        elif op == "^":
            value *= int(base) ** int(exp)
        else:
            value *= int(base)
    return value


def parse_range(text):
    if text.count(":") != 1:
        raise argparse.ArgumentTypeError(f"expected LO:HI, got {text!r}")
    lo, hi = (parse_number(t) for t in text.split(":"))
    if not lo < hi:
        raise argparse.ArgumentTypeError(f"empty range {text!r}: need LO < HI")
    if hi > MAX_BOUND:
        raise argparse.ArgumentTypeError(f"range end {hi} exceeds {MAX_BOUND}")
    return lo, hi


def build_parser():
    ap = argparse.ArgumentParser(
        prog="consecutive_primes.py",
        description="Residue patterns of consecutive primes over disjoint ranges.",
        epilog="See the module docstring for definitions and the LO-S normalisation.")
    sub = ap.add_subparsers(dest="command", required=True)
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--range", dest="ranges", action="append", type=parse_range,
                        metavar="LO:HI", help="half-open range [LO, HI); repeatable, "
                        "ranges must be disjoint (default 0:10^6)")
    common.add_argument("--mod", type=int, default=4, help="modulus q (default 4)")
    group = common.add_mutually_exclusive_group()
    group.add_argument("--classes", default="residue",
                       choices=["residue", "quadratic", "quartic", "quartic-residue"])
    group.add_argument("--partition", help='explicit partition of the units, e.g. "1,4|2,3"')
    common.add_argument("--json", action="store_true", help="print one JSON object")
    common.add_argument("--segment-size", type=int, default=DEFAULT_SEGMENT,
                        help=argparse.SUPPRESS)
    sub.add_parser("count", parents=[common], help="primes per label class")
    tuples = argparse.ArgumentParser(add_help=False)
    tuples.add_argument("--whole", action="store_true",
                        help="count only tuples whose primes all lie in the range "
                        "(default: tuples whose first prime does)")
    sub.add_parser("transitions", parents=[common, tuples], help="consecutive label pairs")
    w = sub.add_parser("words", parents=[common, tuples], help="label words of a given length")
    w.add_argument("--length", type=int, default=3, help="word length (default 3)")
    sub.add_parser("runs", parents=[common], help="maximal runs of equal labels")
    e = sub.add_parser("errors", parents=[common, tuples],
                       help="histogram of the normalised errors 2^N (rho - S_N); q = 4 only")
    e.add_argument("--bits", dest="length", type=int, default=1, metavar="K",
                   help="bins of width 2^-K, 1 <= K <= 16 (default 1)")
    return ap


def main(argv=None):
    ap = build_parser()
    args = ap.parse_args(argv)
    if args.mod < 2:
        ap.error("--mod must be at least 2")
    if args.mod > 10 ** 6:
        ap.error("--mod must be at most 10^6")
    if args.segment_size < 1:
        ap.error("--segment-size must be positive")
    try:
        lab = make_labelling(args.mod, args.classes, args.partition)
    except ValueError as exc:
        ap.error(str(exc))
    ranges = sorted(args.ranges or [(0, 10 ** 6)])
    for (_, h1), (l2, _) in zip(ranges, ranges[1:]):
        if l2 < h1:
            ap.error("ranges overlap; give disjoint ranges")
    if args.command == "transitions":
        args.length = 2
    if args.command == "words" and not 1 <= args.length <= MAX_WORD_LENGTH:
        ap.error(f"--length must be between 1 and {MAX_WORD_LENGTH}")
    if args.command in ("transitions", "words") and len(lab.labels) ** args.length > 10 ** 6:
        ap.error("too many label words; lower --length or use fewer classes")
    if args.command == "errors":
        if lab.q != 4 or args.partition is not None or args.classes != "residue":
            ap.error("errors is defined for rho only: --mod 4 with residue classes")
        if not 1 <= args.length <= 16:
            ap.error("--bits must be between 1 and 16")

    runner = {"count": run_count, "runs": run_runs, "errors": run_errors,
              "transitions": lambda *a: run_words(*a, 2),
              "words": lambda *a: run_words(*a, args.length)}[args.command]
    results = []
    for lo, hi in ranges:
        block = runner(lab, lo, hi, args)
        results.append({"lo": lo, "hi": hi, **block})
    total = total_block(args.command, lab, results, args)

    if args.json:
        out = {"command": args.command, "modulus": lab.q, "labelling": lab.name,
               "labels": lab.labels, "classes": lab.classes, "ranges": results,
               "total": total}
        if args.command in ("transitions", "words", "errors"):
            out["whole"] = args.whole
        if args.command in ("transitions", "words"):
            out["length"] = args.length
            out["prediction_note"] = NOTE
        if args.command == "errors":
            out["bits"] = args.length
            out["denominator"] = 2 ** args.length
            out["convention"] = ERRORS_NOTE
        print(json.dumps(out, indent=1))
        return 0

    print(f"## {args.command}: q = {lab.q}, labelling {lab.name}\n")
    print("Classes: " + "; ".join(f"{x} = {{{','.join(map(str, lab.classes[x]))}}}"
                                  for x in lab.labels) + "\n")
    if args.command in ("transitions", "words"):
        print(NOTE + "\n")
    if args.command == "errors":
        print(ERRORS_NOTE + "\n")
    if args.command in ("transitions", "words", "errors"):
        print("Tuples counted: " + ("all primes in the range" if args.whole
                                    else "first prime in the range") + "\n")
    for r in results:
        print(f"### Range [{r['lo']}, {r['hi']})\n")
        print_block(args.command, lab, r, args)
        print()
    if len(results) > 1:
        print(f"### Total over {len(results)} disjoint ranges\n")
        print_block(args.command, lab, total, args)
        print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
