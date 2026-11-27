#!/usr/bin/env python3
"""Verify finite samples of binary-weighted prime gaps approaching six from above.

Run python3 -B research/check-gap-tails.py for the million cutoff. Add --full
for all published cutoffs. Indices start at zero and p[0] = 2. Endpoints and
threshold comparisons use integer arithmetic throughout.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

import argparse
from array import array
from itertools import islice
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from consecutive_primes import primes_from

SCALE = 2 ** 96
EXTRA_GAPS = 192
POWERS = (5, 10, 15, 20)
# count, minimizing index, prime, floor(10^12 * excess), counts at the four thresholds
EXPECTED = {
    10 ** 4: (1229, 1139, 9199, 5222513238, (5, 0, 0, 0)),
    10 ** 5: (9592, 4622, 44491, 326541707, (26, 2, 0, 0)),
    10 ** 6: (78498, 78101, 994559, 28541846, (144, 13, 1, 0)),
    10 ** 7: (664579, 78101, 994559, 28541846, (664, 29, 1, 0)),
    10 ** 8: (5761455, 4627944, 79244741, 16868224, (3289, 110, 2, 0)),
}


def gap_tail_bound(index):
    """Sum the quadratic upper bound on p[index+j+1] against 2^(-j-1)."""
    a = index + 4
    return 16 * (a * a + 2 * a + 3)


def independent_excess(prime):
    """Enclose the excess by summing an independent local prime list in forward order."""
    prefix = 0
    last = prime
    for _ in range(EXTRA_GAPS):
        candidate = last + 1
        while any(candidate % d == 0 for d in range(2, isqrt(candidate) + 1)):
            candidate += 1
        prefix = 2 * prefix + candidate - last
        last = candidate
    denominator = 2 ** EXTRA_GAPS
    lower = prefix - 6 * denominator
    # The zero-based index of any prime is smaller than the prime itself.
    return lower, lower + gap_tail_bound(last), denominator


def verify(cutoff):
    stream = primes_from(2)
    primes = array('Q')
    for p in stream:
        primes.append(p)
        if p >= cutoff:
            break
    count = len(primes) - 1
    primes.extend(islice(stream, EXTRA_GAPS))
    index = len(primes) - 1
    lo, hi = 0, SCALE * gap_tail_bound(index)
    target = 6 * SCALE
    thresholds = tuple(target + (SCALE >> power) for power in POWERS)
    counts = [0] * len(thresholds)
    best = second = None
    for i in reversed(range(index)):
        gap = primes[i + 1] - primes[i]
        lo = (gap * SCALE + lo) // 2
        hi = (gap * SCALE + hi + 1) // 2
        if i >= count:
            continue
        if lo <= target <= hi:
            raise ArithmeticError(f"unresolved comparison to 6 at {i}")
        if hi < target:
            continue
        for j, threshold in enumerate(thresholds):
            if lo <= threshold <= hi:
                raise ArithmeticError(f"unresolved threshold {POWERS[j]} at {i}")
            counts[j] += hi < threshold
        item = (lo, hi, i)
        if best is None or item < best:
            second, best = best, item
        elif second is None or item < second:
            second = item
    if best is None or second is None or best[1] >= second[0]:
        raise ArithmeticError("intervals do not certify a unique minimum")
    lo, hi, i = best
    prime = primes[i]
    value = 10 ** 12 * (lo - target) // SCALE
    left, right, den = independent_excess(prime)
    if not (value * den < left * 10 ** 12 and right * 10 ** 12 < (value + 1) * den):
        raise ArithmeticError("independent forward sum does not certify the displayed interval")
    if hi * den < target * den + left * SCALE or (lo - target) * den > right * SCALE:
        raise ArithmeticError("independent enclosures are disjoint")
    result = (count, i, prime, value, tuple(counts))
    if result != EXPECTED[cutoff]:
        raise ArithmeticError(f"expected {EXPECTED[cutoff]}, obtained {result}")
    print(cutoff, *result, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="verify all five cutoffs through 10^8")
    args = parser.parse_args()
    for cutoff in EXPECTED if args.full else (10 ** 6,):
        verify(cutoff)
