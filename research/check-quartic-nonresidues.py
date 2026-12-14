#!/usr/bin/env python3
"""Count quadratic and quartic failures over primes P ≡ 1 mod 4 with 2 a fourth power.

All cutoffs are strict. The finite counts use modular exponentiation and a sieve,
checked against trial division and direct sets of powers on small moduli. The
rational intervals concern the predicted limiting masses, via geometric remainders.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

import argparse
from collections import Counter
from fractions import Fraction
from math import isqrt


def primes_below(limit):
    sieve = bytearray(b'\1') * limit
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(limit - 1) + 1):
        if sieve[p]:
            sieve[p * p:limit:p] = bytes((limit - 1 - p * p) // p + 1)
    return [p for p, prime in enumerate(sieve) if prime]


def trial_primes(limit):
    return [n for n in range(2, limit)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def exponent_status(q, p):
    if q % p == 0:
        return 'excluded'
    value = pow(q, (p - 1) // 4, p)
    if value == 1:
        return 'fourth'
    if value == p - 1:
        return 'square-only'
    return 'nonsquare'


def first_failures(p, odd_primes, status):
    quartic = None
    for q in odd_primes:
        result = status(q, p)
        if result in ('square-only', 'nonsquare') and quartic is None:
            quartic = q
        if result == 'nonsquare':
            return quartic, q
    raise ValueError(f'prime list does not reach the first failures modulo {p}')


def check_small(limit):
    """Test the sieve and all residue statuses by direct enumeration, including zero."""
    primes = trial_primes(limit)
    assert primes_below(limit) == primes
    population = []
    for p in primes:
        if p % 4 != 1:
            continue
        squares = {r * r % p for r in range(p)}
        fourths = {r ** 4 % p for r in range(p)}

        def direct_status(q, _p):
            if q % p == 0:
                return 'excluded'
            if q % p in fourths:
                return 'fourth'
            if q % p in squares:
                return 'square-only'
            return 'nonsquare'

        for q in range(p):
            assert exponent_status(q, p) == direct_status(q, p), (p, q)
        if 2 in fourths:
            assert exponent_status(2, p) == 'fourth'
            expected = first_failures(p, primes[1:], direct_status)
            assert first_failures(p, primes[1:], exponent_status) == expected
            population.append((p, *expected))
    return population


def prefix_interval(primes, denominator, first_weight):
    partial = sum((first_weight / denominator ** j for j, p in enumerate(primes)
                   if p % 4 == 3), Fraction(0))
    tail = first_weight / denominator ** len(primes) / (1 - Fraction(1, denominator))
    return partial, partial + tail


def census(primes):
    odd_primes = primes[1:]
    pairs = Counter()
    first_statuses = Counter()
    for p in odd_primes:
        if p % 4 != 1 or exponent_status(2, p) != 'fourth':
            continue
        pair = first_failures(p, odd_primes, exponent_status)
        pairs[pair] += 1
        first_statuses[tuple(exponent_status(q, p) for q in (3, 5))] += 1
    return pairs, first_statuses


def higher_census(primes, radix, direct=False):
    """Count both genuine least values on moduli with two a power of the specified even radix."""
    pairs = Counter()
    for p in primes:
        if p % radix != 1:
            continue
        if direct:
            powers = {pow(r, radix, p) for r in range(1, p)}
            squares = {r * r % p for r in range(1, p)}
            if 2 not in powers:
                continue
            least_higher = next(a for a in range(1, p) if a not in powers)
            least_square = next(a for a in range(1, p) if a not in squares)
        else:
            if pow(2, (p - 1) // radix, p) != 1:
                continue
            least_higher = next(q for q in primes if pow(q, (p - 1) // radix, p) != 1)
            least_square = next(q for q in primes if pow(q, (p - 1) // 2, p) != 1)
        pairs[least_higher, least_square] += 1
    return pairs


def forty_two_signs(primes, direct=False):
    """Record the square signs in the order 3, 7, 5 on the eligible population."""
    signs = {}
    for p in primes:
        if p % 42 != 1:
            continue
        if direct:
            if not any(pow(a, 42, p) == 2 for a in range(p)):
                continue
            squares = {a * a % p for a in range(p)}
            signs[p] = ''.join('+' if q in squares else '-' for q in (3, 7, 5))
        else:
            if pow(2, (p - 1) // 42, p) != 1:
                continue
            signs[p] = ''.join('+' if pow(q, (p - 1) // 2, p) == 1 else '-' for q in (3, 7, 5))
    return signs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=1_000_000)
    parser.add_argument('--oracle-limit', type=int, default=200)
    parser.add_argument('--prefix', type=int, default=24)
    parser.add_argument('--sextic', action='store_true', help='also count sixth-power eligible prime moduli')
    parser.add_argument('--octic', action='store_true', help='also compare the octic-eligible prime population')
    parser.add_argument('--tenth', action='store_true', help='include tenth powers and the ramified test at five')
    parser.add_argument('--forty-two', action='store_true', help='count the square signs at 3, 7 and 5')
    args = parser.parse_args()
    if min(args.limit, args.oracle_limit) < 8 or args.prefix < 1:
        parser.error('both cutoffs must be at least 8 and the prefix must be positive')
    primes = primes_below(args.limit)
    if len(primes) <= args.prefix:
        parser.error('the main cutoff must contain at least --prefix odd primes')

    if args.forty_two:
        small = trial_primes(22_000)
        direct = forty_two_signs(small, direct=True)
        assert direct == forty_two_signs(primes_below(22_000))
        assert direct[2143][:2] == '--' and direct[21169][:2] == '++'
        signs = forty_two_signs(primes)
        assert all(s[:2] == ('++' if p % 4 == 1 else '--') for p, s in signs.items())
        least = Counter(next(q for q in range(1, p) if pow(q, (p - 1) // 2, p) == p - 1)
                        for p in signs)
        assert least[3] == sum(s.startswith('--') for s in signs.values())
        assert least[5] == sum(s == '++-' for s in signs.values()) and not least[7]
        class_three = sum(c for q, c in least.items() if q % 4 == 3)
        bounds = prefix_interval(primes[1:args.prefix + 1], 2, Fraction(1, 2))
        lo, hi = (2 * x - Fraction(3, 4) for x in bounds)
        print(f'Direct 42nd-power oracle P < 22000 (3, 7, 5): {direct}')
        print(f'42nd-power eligible P < {args.limit}: {len(signs)}, '
              f'(3, 7, 5): {sorted(Counter(signs.values()).items())}')
        print(f'  least nonsquare counts {sorted(least.items())}, class three {class_three}/{len(signs)}')
        print(f'  limiting class-three enclosure from {args.prefix} odd primes [{lo}, {hi}]')

    oracle = check_small(args.oracle_limit)
    print(f'Direct power-set oracle P < {args.oracle_limit}: {oracle}')
    print('Predicted conditional masses (exact closed enclosures):')
    laws = [('quadratic class 3', 2, Fraction(1, 2)),
            ('quartic class 3', 4, Fraction(3, 4)),
            ('coincident class 3', 4, Fraction(1, 2))]
    for name, base, first_weight in laws:
        bounds = prefix_interval(primes[1:args.prefix + 1], base, first_weight)
        print(f'  {name}: [{bounds[0]}, {bounds[1]}]')

    prefix = primes[1:args.prefix + 1]
    quadratic = prefix_interval(prefix, 2, Fraction(1, 2))
    coincident = prefix_interval(prefix, 4, Fraction(1, 2))
    lower = 3 * (quadratic[0] - coincident[1])
    upper = 3 * (quadratic[1] - coincident[0])
    print(f'  quadratic class 3 given distinct failures: [{lower}, {upper}]')

    pairs, first_statuses = census(primes)
    eligible = sum(pairs.values())
    print(f'P < {args.limit}: {len(primes)} primes, {eligible} eligible')

    def report(name, value):
        share = Fraction(value, eligible) if eligible else 'no eligible moduli'
        print(f'  {name}: {value}, share {share}')

    report('quadratic class 3', sum(c for (_, q), c in pairs.items() if q % 4 == 3))
    report('quartic class 3', sum(c for (q, _), c in pairs.items() if q % 4 == 3))
    report('coincident', sum(c for (r, q), c in pairs.items() if r == q))
    report('coincident class 3', sum(c for (r, q), c in pairs.items() if r == q and q % 4 == 3))
    distinct = sum(c for (r, q), c in pairs.items() if r != q)
    distinct_three = sum(c for (r, q), c in pairs.items() if r != q and q % 4 == 3)
    if distinct:
        print(f'  quadratic class 3 given distinct failures: {distinct_three}/{distinct}')
    print(f'First two status counts for q = 3, 5: {sorted(first_statuses.items())}')
    print(f'Most frequent (least quartic, least quadratic) pairs: {pairs.most_common(8)}')
    for enabled, radix, label in [(args.octic, 8, 'Octic'), (args.sextic, 6, 'Sextic'),
                                  (args.tenth, 10, 'Tenth-power')]:
        if not enabled:
            continue
        small = trial_primes(args.oracle_limit)
        assert higher_census(small, radix) == higher_census(small, radix, direct=True)
        pairs = higher_census(primes, radix)
        distinct = sum(c for (r, q), c in pairs.items() if r < q)
        distinct_three = sum(c for (r, q), c in pairs.items() if r < q and q % 4 == 3)
        quadratic_three = sum(c for (_, q), c in pairs.items() if q % 4 == 3)
        matched = prefix_interval(prefix, radix, Fraction(1, 2))
        scale = Fraction(2 * (radix - 1), radix - 2)
        if radix == 10:
            scale = Fraction(45, 11)
            assert all(q != 5 for _, q in pairs)
            print(f'  limiting quadratic class 3: [{2 * quadratic[0] - Fraction(1, 2)}, '
                  f'{2 * quadratic[1] - Fraction(1, 2)}]')
        print(f'{label}-eligible P < {args.limit}: {sum(pairs.values())}, quadratic class 3: {quadratic_three}')
        print(f'  quadratic class 3 given distinct failures: {distinct_three}/{distinct}')
        print(f'  limiting interval: [{scale * (quadratic[0] - matched[1])}, '
              f'{scale * (quadratic[1] - matched[0])}]')



if __name__ == '__main__':
    main()
