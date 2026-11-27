#!/usr/bin/env python3
"""Check affine error rates for congruence predictions of the least quadratic nonresidue.

Run with --limit 1000000 to include the prime census. Symbolic rates are pairs
(a, b) for a + b*rho. Finite computations use exact integer or rational arithmetic.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb, gcd, isqrt, lcm, prod


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def odd_primes(count):
    primes = []
    p = 3
    while len(primes) < count:
        if is_prime(p):
            primes.append(p)
        p += 2
    return primes


def bit_prefix(primes):
    a = 0
    for p in primes:
        a = 2 * a + int(p % 4 == 3)
    return a


def eligible_classes(modulus, primes):
    """Classify each eligible class of the common refinement by testing a prime representative."""
    base = lcm(modulus, 8 * prod(primes))
    remaining = base
    for p in [2, *primes]:
        while remaining % p == 0:
            remaining //= p
    if remaining != 1:
        raise ValueError("prefix must include every odd prime factor of the modulus")
    classes = []
    for c in range(base):
        if c % 8 not in (1, 7) or gcd(c, base) != 1:
            continue
        p = c
        while not is_prime(p):
            p += base
        resolved = next((r % 4 == 3 for r in primes if pow(r, (p - 1) // 2, p) == p - 1), None)
        classes.append((c, resolved))
    return classes


def affine_rate(classes, primes, rule):
    """Use the conditional tail law E_N = 2^N rho - A_N on every unresolved class."""
    offset = slope = 0
    prefix = bit_prefix(primes)
    for c, outcome in classes:
        guess = rule(c)
        if outcome is not None:
            offset += guess != outcome
        else:
            sign = 1 - 2 * guess
            offset += guess - sign * prefix
            slope += sign * (1 << len(primes))
    return Fraction(offset, len(classes)), Fraction(slope, len(classes))


def check_all_rules(depth):
    primes = odd_primes(depth)
    q = 8 * prod(primes)
    classes = eligible_classes(q, primes)
    indices = {c: i for i, (c, _) in enumerate(classes)}
    observed = Counter()
    for mask in range(1 << len(classes)):
        rate = affine_rate(classes, primes, lambda c: (mask >> indices[c]) & 1)
        observed[rate] += 1

    h = len(classes)
    u, rem = divmod(h, 1 << depth)
    if rem or u != sum(value is None for _, value in classes):
        raise ArithmeticError("unresolved class count disagrees with its predicted density")
    expected = {}
    for j in range(h - u + 1):
        for k in range(u + 1):
            a = Fraction(j + k - (u - 2 * k) * bit_prefix(primes), h)
            b = Fraction((u - 2 * k) * (1 << depth), h)
            expected[a, b] = comb(h - u, j) * comb(u, k)
    if observed != expected:
        raise ArithmeticError("exhaustive rule census disagrees with affine multiplicities")
    print(f"modulus {q}: {h} eligible classes, {1 << h} rules, {len(observed)} distinct rates")


def check_budgets():
    primes = odd_primes(128)
    numerator = bit_prefix(primes)
    denominator = 1 << len(primes)
    rows = [(8, 2, 2, 3), (16, 5, 4, 22), (32, 8, 8, 179),
            (64, 14, 14, 11475), (128, 24, 22, 11750764)]
    for bits, k, first, rounded in rows:
        cost = 4 * prod(primes[:k])
        if not cost < 2 ** bits <= cost * primes[k]:
            raise ArithmeticError("incorrect budget cutoff")
        # Nearest grid point reduces to its first possible depth. Both endpoints
        # of the prefix interval lie strictly inside a single open rounding cell.
        lo = (2 * rounded - 1) * denominator
        hi = (2 * rounded + 1) * denominator
        if not lo < 2 ** (k + 1) * numerator < 2 ** (k + 1) * (numerator + 1) < hi:
            raise ArithmeticError("unresolved rounding at the claimed depth")
        grid = Fraction(rounded, 1 << k)
        if grid.denominator != 1 << first:
            raise ArithmeticError("incorrect least depth")
        print(f"{bits}-bit budget: depth {k}, first attainment {first}, nearest dyadic {grid}")


def one_third(c):
    c %= 144
    resolved = c % 12 in (5, 7)
    lift = c // 24
    return lift != 0 if resolved else lift < 3


def half_rho(c):
    c %= 480
    nonsquare3 = c % 12 in (5, 7)
    nonsquare5 = c % 5 in (2, 3)
    flip = c // 120 == 0
    if nonsquare3 or nonsquare5:
        return nonsquare3 != flip
    return flip


def prime_census(limit, rules):
    sieve = bytearray([1]) * limit
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit - 1) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((limit - 1 - p * p) // p + 1)
    errors = [0] * len(rules)
    eligible = 0
    for p in range(3, limit, 2):
        if not sieve[p] or pow(2, (p - 1) // 2, p) != 1:
            continue
        eligible += 1
        r = 3
        while pow(r, (p - 1) // 2, p) != p - 1:
            r += 1
        for i, (_, _, rule, _) in enumerate(rules):
            errors[i] += rule(p) != (r % 4 == 3)
    return eligible, errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, help="also count eligible prime moduli strictly below this bound")
    args = parser.parse_args()
    if args.limit is not None and args.limit < 2:
        parser.error("--limit must be at least two")
    for depth in range(3):
        check_all_rules(depth)
    check_budgets()
    rules = [(8, 0, lambda c: c % 8 == 1, (Fraction(1, 2), 0)),
             (24, 1, lambda c: c % 24 in (1, 7, 17), (Fraction(1, 4), 0)),
             (144, 1, one_third, (Fraction(1, 3), 0)),
             (480, 2, half_rho, (0, Fraction(1, 2)))]
    for m, depth, rule, expected in rules:
        primes = odd_primes(depth)
        rate = affine_rate(eligible_classes(m, primes), primes, rule)
        if rate != expected:
            raise ArithmeticError(f"modulus {m}: expected {expected}, obtained {rate}")
        print(f"rule modulo {m}: a={rate[0]}, b={rate[1]}")
    if args.limit is not None:
        count, errors = prime_census(args.limit, rules)
        for (m, _, _, _), mistakes in zip(rules, errors):
            print(f"below {args.limit}, modulus {m}: {mistakes}/{count} errors")


if __name__ == "__main__":
    main()
