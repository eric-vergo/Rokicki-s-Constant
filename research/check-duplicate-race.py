#!/usr/bin/env python3
"""Compare integer translates, signed pair sums and squared shift averages.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
"""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt, prod


def check(primes, n, width, marks, stride, copies):
    support = primes[:n]
    rows = [[prod(1 if primes[m + stride*i + j] % 4 == 1 else -1 for j in marks)
             for m in range(n)] for i in range(copies)]
    pulse = [[m for m, p in enumerate(support) if x - width < p <= x]
             for x in range(support[-1] + width)]
    pairs = list(combinations(range(n), 2))

    def overlap(m, k):
        return max(0, width - support[k] + support[m])

    energy = unweighted = damped = 0
    for a, b in product(rows, repeat=2):
        signs = [x*y for x, y in zip(a, b)]
        energy += sum(sum(signs[m] for m in window)**2 for window in pulse)
        unweighted += sum(signs[m]*signs[k]*overlap(m, k) for m, k in pairs)
        damped += sum(Fraction(signs[m]*signs[k]*overlap(m, k), 3**(k-m))
                      for m, k in pairs)

    def square(m, k):
        return sum(row[m]*row[k] for row in rows)**2

    norm = n*width*copies**2
    assert energy == norm + 2*unweighted
    assert unweighted == sum(overlap(m, k)*square(m, k) for m, k in pairs)
    assert damped == sum(Fraction(overlap(m, k)*square(m, k), 3**(k-m)) for m, k in pairs)
    triples = sum(support[k] - support[m] <= width
                  for m, _, k in combinations(range(n), 3))
    for threshold in range(1, n+1):
        tail = sum(overlap(m, k) for m, k in pairs if k-m-1 >= threshold)
        assert threshold*tail <= width*triples
    return energy, Fraction(unweighted, norm), Fraction(damped, norm)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable all checks')
    primes = [p for p in range(3, 600, 2) if all(p % d for d in range(2, isqrt(p)+1))]
    cases = 0
    for n, width, marks, copies in product((1, 4, 7, 12), (1, 2, 5, 10, 17),
                                           ((0,), (0, 2), (1, 2, 4)), (1, 2, 3, 5)):
        check(primes, n, width, marks, max(marks)+1, copies)
        cases += 1
    print(f'{cases} exact checks passed')
    for marks in ((0,), (0, 2)):
        energy, ordinary, damped = check(primes, 4, 10, marks, max(marks)+1, 3)
        print(f'J={marks}, total energy {energy}, ordinary {ordinary}, damped {damped}')
