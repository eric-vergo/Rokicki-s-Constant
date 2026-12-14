#!/usr/bin/env python3
"""Exact positive residue and centered orbit checks for Erdős problem 251.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""
from itertools import islice
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from consecutive_primes import primes_from

SCALE = 1 << 96
DENOMINATORS = (1, 2, 3, 5, 7, 31, 257)
EXPONENTS = (8, 12, 16, 18)


def centered(x, d):
    t = x % d
    return min(t, d-t)


def packet(p, n, length):
    a = 0
    for i in range(n, n+length):
        a = 2*a + p[i+1] - p[i]
    return a


def controls():
    # Alternating gaps 2,4 have gap tails 8/3,10/3 and full value 14/3.
    p = [2]
    for j in range(100):
        p.append(p[-1] + (2 if j % 2 == 0 else 4))
    for length in range(12):
        d = 1 << length
        for n in range(64):
            a = packet(p, n, length)
            end = 8 + 2*((n+length) % 2)
            assert 3*a + end == d*(8+2*(n % 2))
            r = d - (3*a % d)
            assert 1 <= r <= end
            assert r == (end-1) % d + 1
            if length >= 4:
                assert r == end
    assert 8-3*packet(p, 1, 3) % 8 == 8
    # Gaps 1,2,2,... have full value 7/2. At n>=1 the denominator clears
    # even with b=1. The positive representative is min(2,D).
    p = [2] + [2*n+1 for n in range(1, 100)]
    for length in range(12):
        d = 1 << length
        assert d-2*packet(p, 0, length) % d <= (3 if not length else 4)
        assert d-packet(p, 1, length) % d == min(d, 2)
    print("Rational controls 14/3 and 7/2 passed, including zero residue.")


def prime_tails(p):
    # Outward-rounded T_i. The last upper bound is GapTailWitness.primeTail_le.
    i = len(p)-1
    lo = [0]*len(p)
    hi = [0]*len(p)
    lo[i] = p[i]*SCALE
    hi[i] = 16*((i+4)**2 + 2*(i+4) + 3)*SCALE
    for j in reversed(range(i)):
        lo[j] = (lo[j+1] + p[j]*SCALE)//2
        hi[j] = (hi[j+1] + p[j]*SCALE+1)//2
    assert max(y-x for x, y in zip(lo[:-192], hi[:-192])) <= 2
    return lo, hi


def sample(p, lo, hi, n, length):
    d = 1 << length
    begin, end = n+length, 2*n+length
    ub = hi[end]-lo[begin]
    a = packet(p, n, length) % d
    totals = [[0, 0, 0] for _ in DENOMINATORS]
    for i in range(n, 2*n):
        if i in (n, n+1, 2*n-1):
            assert a == packet(p, i, length) % d
        for b, row in zip(DENOMINATORS, totals):
            r = d - b*a % d
            row[0] += r
            row[1] += min(r, d-r)
            row[2] += centered(b*lo[i], SCALE)
        a = (2*a+p[i+length+1]-p[i+length]) % d
    for b, (positive, symmetric, orbit) in zip(DENOMINATORS, totals):
        # True mean orbit is enclosed by orbit +/- 2*b*n in units of SCALE.
        assert abs(symmetric*SCALE-orbit*d) <= b*ub + 2*b*n*d
        print(n, length, b, positive, symmetric,
              f"{positive/(n*d):.6f} {symmetric/(n*d):.6f} {orbit/(n*SCALE):.6f}",
              "excluded" if positive*SCALE > b*ub else "inconclusive")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks")
    controls()
    p = list(islice(primes_from(2), 2*(1 << max(EXPONENTS)) + 256))
    assert p[:5] == [2, 3, 5, 7, 11]
    lo, hi = prime_tails(p)
    print("N L b sum_R sum_center mean_R/D mean_center/D orbit_mean verdict")
    for e in EXPONENTS:
        t = (e-1).bit_length()
        for length in (t, 2*t, 3*t+2):
            sample(p, lo, hi, 1 << e, length)
