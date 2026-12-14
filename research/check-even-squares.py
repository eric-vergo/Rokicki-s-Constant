#!/usr/bin/env python3
"""Check the finite sign constraints and genuine least nonsquares for 55 even radices.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

from collections import Counter
from fractions import Fraction
from math import isqrt, prod

LIMIT = 1_000_000
DIRECT_LIMIT = 5_000
RADICES = sorted(set(range(2, 102, 2)) | {128, 168, 192, 210, 256})
DISPLAY = {2, 4, 6, 8, 10, 12, 16, 24, 30, 42, 60, 84}


def primes_below(limit):
    sieve = bytearray(b'\x01') * limit
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit - 1) + 1):
        if sieve[p]:
            sieve[p * p:limit:p] = bytes(len(range(p * p, limit, p)))
    return [p for p in range(2, limit) if sieve[p]]


def census(b, primes):
    divisors = [q for q in primes[1:] if q <= b and b % q == 0]
    common = next((q for q in divisors if b % 4 and q % 4 == 3), None)
    fresh = [q for q in primes[1:] if b % q or q == common]
    outsiders = [q for q in fresh[:4] if b % q][:2]
    histogram = Counter()
    signs = Counter()
    for p in primes:
        if p % b != 1:
            continue
        eligible = pow(2, (p - 1) // b, p) == 1
        if p < DIRECT_LIMIT:
            assert eligible == any(pow(a, b, p) == 2 for a in range(1, p)), (p, b)
        if not eligible:
            continue

        def square(q):
            return pow(q, (p - 1) // 2, p) != p - 1

        assert square(2)
        assert all(square(q) == (q % 4 == 1 or p % 4 == 1) for q in divisors)
        least = next(n for n in range(2, p) if not square(n))
        if p < DIRECT_LIMIT:
            squares = {a * a % p for a in range(p)}
            assert least == next(n for n in range(2, p) if n not in squares)
        assert least == next(q for q in fresh if not square(q))
        histogram[least] += 1
        signs[(p % 4 == 1, *map(square, outsiders))] += 1
    lower = sum(Fraction(1, 2 ** (i + 1)) for i, q in enumerate(fresh[:24]) if q % 4 == 3)
    upper = lower + Fraction(1, 2 ** 24)
    assert (lower > Fraction(1, 2)) == (fresh[0] % 4 == 3)
    assert (upper < Fraction(1, 2)) == (fresh[0] % 4 == 1)
    assert (fresh[0] == 3) == (b % 12 != 0)
    if b in DISPLAY:
        assert len(signs) == (4 if b % 4 == 0 else 8)
        three = sum(v for q, v in histogram.items() if q % 4 == 3)
        print(f'b={b} cells={len(signs)} first={fresh[0]} observed={three}/{sum(histogram.values())} '
              f'limit=[{lower}, {upper}]')


def prefix_value(primes):
    return sum((Fraction(1, 2 ** (i + 1)) for i, q in enumerate(primes) if q % 4 == 3),
               Fraction())


def check_prefixes(odd):
    for word in range(64):
        chosen = []
        stream = iter(odd)
        for digit in f'{word:06b}':
            chosen.append(next(p for p in stream if (p % 4 == 3) == (digit == '1')))
        b = 4 * prod(q for q in odd if q < chosen[-1] and q not in chosen)
        kept = [q for q in odd[:odd.index(chosen[-1]) + 1] if b % q]
        assert chosen == kept and prefix_value(kept) == Fraction(word, 64)

    def coordinates(b, end):
        original = odd[:odd.index(end) + 1]
        kept = [q for q in original if b % q]
        slope = 2 ** (len(original) - len(kept))
        return slope, prefix_value(kept) - slope * prefix_value(original)

    assert coordinates(28, 11) == coordinates(44, 11) == (2, Fraction(-3, 4))
    assert coordinates(12, 5) == (2, -1)
    assert coordinates(20, 5) == (2, Fraction(-1, 2))
    assert coordinates(2244, 19) == (8, Fraction(-21, 4))
    assert [p for p in odd[:7] if 2244 % p] == [5, 7, 13, 19]
    print('Checked all 64 six-bit words and exact affine coordinates at 12, 20, 28, 44, 2244.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable all checks')
    primes = primes_below(LIMIT)
    check_prefixes(primes[1:])
    for radix in RADICES:
        census(radix, primes)
    print(f'Checked {len(RADICES)} radices below P={LIMIT} with direct power checks below {DIRECT_LIMIT}.')
