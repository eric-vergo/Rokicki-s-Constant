#!/usr/bin/env python3
"""Compare the exact even-radix strata with direct deletion and decode the prime digits.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

from collections import Counter
from fractions import Fraction
from math import isqrt, prod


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


def retain(word, shared, p, divides):
    if not divides:
        return word + str(int(p % 4 == 3)), shared
    if shared and p % 4 == 3:
        return word + '1', False
    return word, shared


def period_counts(primes, k):
    states = Counter({('', True): 1, ('', False): 1})
    d = 2
    for p in primes:
        d *= p
        new = Counter()
        for (word, shared), count in states.items():
            if len(word) == k:
                new[word, shared] += count * p
            else:
                new[retain(word, shared, p, False)] += count * (p - 1)
                new[retain(word, shared, p, True)] += count
        states = new
    counts = Counter()
    for (word, _), count in states.items():
        counts[word if len(word) == k else None] += count
    assert sum(counts.values()) == d
    assert Fraction(counts[None], d) <= Fraction(k, primes[len(primes) - k])
    return d, counts


def check_words(primes):
    for k in range(1, 5):
        d, counts = period_counts(primes[:6], k)
        direct = Counter()
        for m in range(1, d + 1):
            b = 2 * m
            shared = next((q for q in primes[:6] if b % 4 and q % 4 == 3 and b % q == 0), None)
            word = ''.join(str(int(q % 4 == 3)) for q in primes[:6] if b % q or q == shared)
            direct[word[:k] if len(word) >= k else None] += 1
        assert direct == counts
    print(f'Checked all length 1 through 4 cell counts directly in a full period of {d}.')
    for k in range(1, 9):
        d, counts = period_counts(primes[:32], k)
        assert len(counts) == 2 ** k + 1
        if k == 2:
            for word in ['00', '01', '10', '11']:
                print(f'Cell {word}, approximate mass {float(Fraction(counts[word], d)):.12f}')
        if k in (2, 8):
            print(f'Undecided at length {k} after 32 primes: {float(Fraction(counts[None], d)):.4g}')


def check_restorations(primes):
    """Check the product weights, translation counts and the spare-digit exception."""
    d = 2 * prod(primes)
    counts = Counter((m % 2, frozenset(p for p in primes if m % p == 0))
                     for m in range(1, d + 1))
    assert len(counts) == 2 ** (len(primes) + 1)

    def indices(parity, hits):
        spare = next((q for q in primes if parity and q in hits and q % 4 == 3), None)
        return [q for q in primes if q not in hits or q == spare]

    total = 0
    mean = sum(Fraction(1, p) for p in primes)
    variance = Fraction()
    for (parity, hits), count in counts.items():
        assert count == prod(p - 1 for p in primes if p not in hits)
        variance += count * (len(hits) - mean) ** 2 / d
        kept = indices(parity, hits)
        assert len(hits) - 1 <= len(primes) - len(kept) <= len(hits)
        for p in primes:
            if p not in kept:
                assert counts[parity, hits - {p}] == (p - 1) * count
                assert indices(parity, hits - {p}) == sorted(kept + [p])
                total += 1
    assert variance == sum(Fraction(p - 1, p * p) for p in primes) <= mean
    print(f'Checked {total} restorations on {len(counts)} masks against all {d} residues.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable all checks')
    odd = list(odd_primes())
    check_orbit(odd, *check_frequency(odd, 1_000_000))
    check_words(odd)
    check_restorations(odd[:4])
