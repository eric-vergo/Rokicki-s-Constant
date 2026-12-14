#!/usr/bin/env python3
"""Exact checks of the twisted divisor projection, including a discarded prime.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

from fractions import Fraction
from functools import cache
from math import gcd, lcm


@cache
def phi(r):
    return sum(gcd(i, r) == 1 for i in range(1, r + 1))


@cache
def mu(r):
    return 1 if r == 1 else -sum(mu(d) for d in range(1, r) if r % d == 0)


def ramanujan(r, h):
    return sum(d * mu(r // d) for d in range(1, r + 1) if h % d == r % d == 0)


def odd_prime(n):
    return n >= 3 and all(n % k for k in range(2, n))


def projection(limit, excluded):
    indices = [r for r in range(1, limit + 1) if gcd(r, excluded) == 1]
    coeff = {d: sum(Fraction(d * mu(d) * mu(r)**2, phi(r)) for r in indices if r % d == 0)
             for d in indices}
    test = {n: sum(v for d, v in coeff.items() if n % d == 0) for n in range(1, 43)}
    for n in test:
        assert test[n] == sum(Fraction(mu(r) * ramanujan(r, n), phi(r)) for r in indices)
    for h in range(-18, 19):
        model = sum(Fraction(mu(r)**2 * ramanujan(r, h), phi(r)**2) for r in indices)
        assert model == sum(v / phi(d) for d, v in coeff.items() if gcd(d, h) == 1)
        assert model == sum(v * w / lcm(d, e) for d, v in coeff.items() for e, w in coeff.items()
                            if h % gcd(d, e) == 0)
    return test


def check_window(test, start, end, width):
    cosine = [1, 0, -1, 0]
    sine = [0, 1, 0, -1]
    energy = norm = mixed = 0
    for x in range(start, end + width):
        window = range(max(start, x - width + 1), min(x, end) + 1)
        u = sum(odd_prime(n) * sine[n % 4] for n in window)
        v = sum(test[n] * sine[n % 4] for n in window)
        w = sum(test[n] * cosine[n % 4] for n in window)
        energy += u * u
        norm += v * v + w * w
        mixed += u * v

    def weighted(f):
        return sum((width - abs(h)) * cosine[h % 4] *
                   sum(f(n) * test[n + h] for n in range(start, end + 1) if start <= n + h <= end)
                   for h in range(1 - width, width))

    assert mixed == weighted(odd_prime)
    assert norm == weighted(test.get)
    assert energy * norm >= mixed**2


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable all checks')
    for excluded in (1, 2, 3, 5):
        count = 0
        for limit in (1, 2, 3, 4, 5, 6, 8, 10):
            trial = projection(limit, excluded)
            for end in (3, 7, 12, 13, 27, 42):
                for width in (1, 2, 3, 5, 6, 10, 18):
                    check_window(trial, 1, end, width)
                    check_window(trial, end // 2 + 1, end, width)
                    count += 1
        print(f'B={excluded}: 296 signed shifts, {count} prefixes and {count} shells passed.')
