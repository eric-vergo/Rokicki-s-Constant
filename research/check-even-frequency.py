#!/usr/bin/env python3
"""Compare the exact even-radix strata with direct deletion and decode the prime digits.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

from fractions import Fraction
from math import isqrt


def odd_primes():
    for p in range(3, 500, 2):
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            yield p


def first_retained(b, primes):
    for p in primes:
        if b % p or (b % 4 and p % 4 == 3):
            return p
    raise AssertionError('Insufficient prime list')


def check_frequency(primes, limit):
    direct = sum(first_retained(2 * m, primes) % 4 == 1 for m in range(1, limit + 1))
    count = 0
    d = 2
    lower = Fraction()
    for p in primes:
        if p % 4 == 1:
            count += limit // d - limit // (d * p)
            lower += Fraction(p - 1, d * p)
        d *= p
        assert count <= direct <= count + limit // d
        if p == 41:
            assert lower == Fraction(4069781721952, 30425026352721)
            assert d == 304250263527210
            print(f'Through {p}, lower={lower} and error strictly between 0 and 1/{d}.')
    assert count == direct
    print(f'Downward bias at {count} of the first {limit} even exponents.')
    return lower, lower + Fraction(1, d)


def check_orbit(primes, lower, upper):
    product = 1
    for p in primes:
        lo = product * (1 - 2 * upper)
        hi = product * (1 - 2 * lower)
        left = lo // 1
        digit = int(p % 4 == 3)
        assert left <= lo < hi <= left + 1
        assert (p - 1) * digit <= p * (lo - left) < p * (hi - left) <= (p - 1) * digit + 1
        product *= p
    print(f'Decoded {len(primes)} prime digits by exact open-interval arithmetic.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable all checks')
    odd = list(odd_primes())
    check_orbit(odd, *check_frequency(odd, 1_000_000))
