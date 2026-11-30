#!/usr/bin/env python3
"""Verify finite samples of binary-weighted prime gaps approaching six from above.

Run python3 -B research/check-gap-tails.py for the million cutoff. Add --full
for all published cutoffs. Indices start at zero and p[0] = 2. Endpoints and
threshold comparisons use integer arithmetic throughout. Add --orbit to check
that all fractional parts in each selected range are distinct.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

import argparse
from array import array
from fractions import Fraction
from itertools import islice
from math import gcd, isqrt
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
    2 * 10 ** 8: (11078937, 10893136, 196447033, 4888356, (5411, 183, 5, 0)),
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


def verify_primorial_wheels():
    """Compare a full coprime period and a certified prime tail at five small starts."""
    modulus = 1
    for prime in (2, 3, 5, 7, 11):
        units = [x for x in range(prime + 1, prime + modulus + 1) if gcd(x, modulus) == 1]
        previous = prime
        numerator = 0
        for x in units:
            numerator = 2 * numerator + x - previous
            previous = x
        wheel = Fraction(numerator, (1 << len(units)) - 1)
        shared = [x for x in range(prime + 1, prime ** 2) if gcd(x, modulus) == 1]
        if any(any(x % d == 0 for d in range(2, isqrt(x) + 1)) for x in shared):
            raise ArithmeticError("composite inside the claimed shared prefix")
        if gcd(prime ** 2, modulus) != 1:
            raise ArithmeticError("square did not survive the primorial sieve")
        last = shared[-1] if shared else prime
        length = len(shared)
        low, high, scale = independent_excess(prime)
        lo = Fraction(low, scale) + 6 - wheel
        hi = Fraction(high, scale) + 6 - wheel
        tail_lower, _, scale = independent_excess(last)
        if not Fraction(1, 2 << length) <= lo <= hi < (Fraction(tail_lower, scale) + 6) / (1 << length):
            raise ArithmeticError("prime enclosure fails the primorial wheel bounds")
        print(f"p={prime} W={modulus} L={length} last={last} first_skip={prime ** 2} "
              f"period={len(units)} wheel={wheel}")
        modulus *= prime


def distance_lower(lo, hi, scale):
    """Lower bound on the distance of [lo, hi] to the nearest multiple of scale."""
    if lo // scale != hi // scale:
        return 0
    return min(lo % scale, scale - hi % scale)


def sorted_orbit_clearance(primes, count):
    """Separate every pair by sorting binary windows of a single finite prime sum."""
    bits = 64
    grid = 1 << bits
    m = len(primes)
    # At each i < count the omitted prime tail contributes less than one grid unit.
    if grid * gap_tail_bound(m) >= 1 << (m - (count - 1)):
        raise ArithmeticError("insufficient extra primes for binary windows")
    carry = window = 0
    windows = []
    for i in reversed(range(m)):
        carry, bit = divmod(carry + primes[i], 2)
        window = (window >> 1) | (bit << (bits - 1))
        if i < count:
            windows.append(window)
    windows.sort()
    # The finite value is less than one grid unit above its window, and its
    # positive omitted tail is also less than one. Intervals can wrap around 1.
    minimum = windows[0] + grid - windows[-1]
    for i in range(1, count):
        minimum = min(minimum, windows[i] - windows[i - 1])
    if minimum <= 2:
        raise ArithmeticError("sorted windows do not separate every fractional part")
    return minimum - 2, grid


def verify(cutoff, orbit=False):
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
    endpoint = None
    clearance = SCALE
    for i in reversed(range(index)):
        gap = primes[i + 1] - primes[i]
        lo = (gap * SCALE + lo) // 2
        hi = (gap * SCALE + hi + 1) // 2
        if i >= count:
            continue
        if orbit:
            if endpoint is None:
                endpoint = (lo, hi)
            else:
                # An earlier collision would propagate to a collision with this endpoint.
                distance = distance_lower(lo - endpoint[1], hi - endpoint[0], SCALE)
                if distance == 0:
                    raise ArithmeticError(f"unresolved orbit collision with endpoint at {i}")
                clearance = min(clearance, distance)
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
    if prime == 196447033:
        fine_cell = 4888356998
        if not (fine_cell * den < left * 10 ** 15 and right * 10 ** 15 < (fine_cell + 1) * den):
            raise ArithmeticError("forward sum does not certify the finer witness interval")
    if hi * den < target * den + left * SCALE or (lo - target) * den > right * SCALE:
        raise ArithmeticError("independent enclosures are disjoint")
    result = (count, i, prime, value, tuple(counts))
    if result != EXPECTED[cutoff]:
        raise ArithmeticError(f"expected {EXPECTED[cutoff]}, obtained {result}")
    print(cutoff, *result, flush=True)
    if orbit:
        pair_lower, pair_grid = sorted_orbit_clearance(primes, count)
        print(f"orbit {cutoff}: {count} distinct; endpoint clearance >= {clearance}/{SCALE}",
              flush=True)
        print(f"all pairs {cutoff}: circular separation > {pair_lower}/{pair_grid}", flush=True)


def congruence_exits(cutoff):
    """Bound 2^L/G at genuine endpoints with the jth gap divisible by 2^(j+1)."""
    stream = primes_from(2)
    primes = array('Q')
    lengths = array('B')
    length = 0
    width = 64
    residues = array('Q')
    residue = 0
    for prime in stream:
        if prime >= cutoff:
            break
        if primes:
            gap = prime - primes[-1]
            valuation = (gap & -gap).bit_length() - 1
            length = min(length + 1, valuation)
            residue = (2 * residue + gap) % (1 << width)
        lengths.append(length)
        residues.append(residue)
        primes.append(prime)
    count = len(primes)
    primes.append(prime)
    primes.extend(islice(stream, EXTRA_GAPS))
    index = len(primes) - 1
    upper = SCALE * gap_tail_bound(index)
    best = Fraction(0)
    carry_best = Fraction(0)
    for i in reversed(range(index)):
        upper = (SCALE * (primes[i + 1] - primes[i]) + upper + 1) // 2
        if i >= count:
            continue
        if i >= width:
            carry_ratio = Fraction(SCALE << width, upper + SCALE * residues[i])
            if carry_ratio > carry_best:
                carry_best, carry_endpoint = carry_ratio, i
        ratio = Fraction(SCALE << lengths[i], upper)
        if ratio > best:
            best, endpoint = ratio, i
    length = lengths[endpoint]
    block = list(primes[endpoint - length:endpoint + 1])
    assert all((y - x) % (2 << j) == 0 for j, (x, y) in enumerate(zip(block, block[1:])))
    _, hi, den = independent_excess(block[-1])
    floor = (den << length) // (hi + 6 * den)
    assert floor == best.numerator // best.denominator
    assert floor * (hi + 6 * den) < den << length
    print(f"congruence exits below {cutoff}: max L={max(lengths)}, best endpoint={block[-1]}, "
          f"L={length}, block={block}, denominator > {floor}")
    if carry_best:
        first = carry_endpoint - width
        numerator = 0
        for j in range(first, carry_endpoint):
            numerator = 2 * numerator + primes[j + 1] - primes[j]
        r = numerator % (1 << width)
        assert r == residues[carry_endpoint]
        _, hi, den = independent_excess(primes[carry_endpoint])
        bound = (den << width) // (hi + (6 + r) * den)
        assert bound == carry_best.numerator // carry_best.denominator
        assert bound * (hi + (6 + r) * den) < den << width
        print(f"modular block: first={primes[first]}, endpoint={primes[carry_endpoint]}, "
              f"L={width}, residue={r}, denominator > {bound}")



if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    cutoffs = parser.add_mutually_exclusive_group()
    cutoffs.add_argument("--full", action="store_true", help="verify all six cutoffs through 200000000")
    cutoffs.add_argument("--cutoff", type=int, choices=EXPECTED, default=10 ** 6,
                         help="verify one published cutoff (default: 1000000)")
    cutoffs.add_argument("--primorial", action="store_true", help="check five full primorial wheels")
    parser.add_argument("--orbit", action="store_true",
                        help="also certify pairwise distinct fractional parts")
    parser.add_argument("--congruence-exits", action="store_true",
                        help="also bound rational denominators using congruent prime gaps")
    args = parser.parse_args()
    if args.primorial:
        if args.orbit or args.congruence_exits:
            parser.error("--orbit and --congruence-exits apply to prime-census cutoffs")
        verify_primorial_wheels()
    else:
        for cutoff in EXPECTED if args.full else (args.cutoff,):
            verify(cutoff, args.orbit)
            if args.congruence_exits:
                congruence_exits(cutoff)
