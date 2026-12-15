#!/usr/bin/env python3
"""Exhaustive reduced weighted-residual search for the original prime reading."""
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)

import argparse
import json
import sys
from fractions import Fraction
from itertools import islice
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from consecutive_primes import primes_from


def prime_interval(bits):
    """Return the lower numerator. Irrationality makes both endpoints strict."""
    value = 0
    for p in islice(primes_from(3, segment=65536), bits):
        value = (value << 1) | (p % 4 == 3)
    return value


def bands(lo, hi, scale, cap):
    """Yield certified (a,b,c,d,ordinary) for each nonempty band b ≤ q < d.

    Take common partial quotients of the open interval by reciprocal inversion.
    A zero lower remainder gives an unbounded upper endpoint. The final
    bracketing fraction only needs denominator above cap, so a lower bound
    on the next quotient can suffice even if that quotient is ambiguous.
    """
    left, dl, right, dr = lo, scale, hi, scale
    p, r, a, b = 0, 1, 1, 0
    ordinary = set()
    while b <= cap:
        low, rem_l = divmod(left, dl)
        if dr:
            high, rem_r = divmod(right, dr)
            high -= rem_r == 0
        else:
            high = None
        c, d = a * low + p, b * low + r
        if low != high and (not b or d <= cap):
            yield None, max(b, 1), None, None, None
            return
        if b:
            sigma = b*c - a*d
            offsets = [sigma * (b*x - a*scale) for x in (lo, hi)]
            if abs(sigma) != 1 or min(offsets) < 0 or max(offsets)*d > scale:
                raise ArithmeticError("invalid open Farey bracket")
            if b < d:
                yield a, b, c, d, ordinary
        if d > cap:
            return
        ordinary.add((c, d))
        p, r, a, b = a, b, c, d
        left, dl, right, dr = dr, rem_r or dr, dl, rem_l


def compare(lo, hi, scale, u, q, height, eta):
    """Classify q²|y-u/q| ≤ height^(-eta) with y strictly in (lo,hi)/scale."""
    l = q * (q*lo - u*scale)
    h = q * (q*hi - u*scale)
    lower, upper = max(l, -h, 0), max(-l, h)
    if lower >= scale:
        return False
    num, den = eta.numerator, eta.denominator
    target = scale ** den
    power = height ** num
    if upper ** den * power <= target:
        return True
    if lower ** den * power >= target:
        return False
    return None


def search(height, bits, eta):
    """Use shiftBandLaw on every signed shift; no fallback over small heights."""
    prefix = prime_interval(bits)
    bound = height.bit_length() - 1
    hits, undecided, uncovered = [], [], []
    count = tested = 0
    for shift in range(-bound, bound + 1):
        n, k = max(shift, 0), max(-shift, 0)
        lo, hi = prefix << n, (prefix + 1) << n
        scale, cap = 1 << (bits + k), height >> n
        for a, b, c, d, ordinary in bands(lo, hi, scale, cap):
            if a is None:
                uncovered.append({"shift": shift, "q_min": b, "q_max": cap})
                break
            count += 1
            # The last admissible step gives the unique q in [b,2b) congruent
            # to d modulo b. Step one is the only other possible nonendpoint.
            steps = {1, (d - b) // b}
            candidates = {(a, b)} | {(c - j*a, d - j*b) for j in steps if j > 0}
            for u, q in sorted(candidates):
                if not b <= q < d or q > cap or u <= 0 or not (u & q & 1):
                    continue
                D, A = q << n, u << k
                if A > D:
                    continue
                if gcd(u, q) != 1:
                    raise ArithmeticError("nonprimitive band candidate")
                tested += 1
                outcome = compare(lo, hi, scale, u, q, D, eta)
                if outcome is False:
                    continue
                forced = D**eta.numerator > 2**eta.denominator
                row = {"a": A, "D": D, "shift": shift, "u": u, "q": q,
                       "ordinary": (u, q) in ordinary, "legendre_forced": forced}
                if outcome is None:
                    undecided.append(row)
                else:
                    if forced and not row["ordinary"]:
                        raise ArithmeticError("contradicts the strict Legendre bound")
                    hits.append(row)
    hits.sort(key=lambda row: (row["D"], row["a"]))
    return {"height_min": 1, "height_max": height, "eta": str(eta), "bits": bits,
            "shift_range": [-bound, bound], "bands": count, "tested": tested,
            "complete": not (undecided or uncovered), "uncovered": uncovered,
            "undecided": undecided, "hit_count": len(hits), "hits": hits}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--height", type=int, default=4096, help="inclusive reduced denominator cap")
    parser.add_argument("--bits", type=int, help="prime digits, by default 3 times cap bit length + 64")
    parser.add_argument("--eta", default="1/4", help="positive rational exponent, e.g. 1/100")
    args = parser.parse_args()
    if args.height < 1 or (args.bits is not None and args.bits < 1):
        parser.error("height and bits must be positive")
    parts = args.eta.split("/")
    if len(parts) > 2 or not all(p.isdecimal() and int(p) > 0 for p in parts):
        parser.error("eta must be a positive integer or ratio of positive integers")
    result = search(args.height, args.bits or 3*args.height.bit_length()+64,
                    Fraction(*map(int, parts)))
    print(json.dumps(result, sort_keys=True))
    return 0 if result["complete"] else 1


if __name__ == "__main__":
    sys.exit(main())
