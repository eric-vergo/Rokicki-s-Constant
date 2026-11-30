#!/usr/bin/env python3
"""Exact census of quadratic approximations to the base-six prime reading on dyadic grids."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import argparse
import json
from fractions import Fraction

from rho import first_primes


def convergent_interval(p, q):
    """Open interval on which the reduced nonintegral p/q is an ordinary convergent."""
    left_den = pow(p, -1, q)
    right_den = q - left_den
    left_num = (p * left_den - 1) // q
    right_num = (p * right_den + 1) // q
    return Fraction(p + left_num, q + left_den), Fraction(p + right_num, q + right_den)


def intersection_status(lo, hi, left, right):
    """The true prime reading is strictly between lo and hi and is irrational."""
    if left <= lo and hi <= right:
        return "yes"
    if hi <= left or right <= lo:
        return "no"
    return "unresolved"


def census(limit, guard=24):
    primes = first_primes(limit + guard + 1)[1:]
    digits = [int(p % 4 == 3) for p in primes]
    modulus = 1
    residue = 0
    quotient = 0
    hits = []
    for u, bit in enumerate(digits[:limit], start=1):
        modulus *= 3
        residue = 6 * residue + bit
        carry = int(residue >= modulus)
        residue -= carry * modulus
        quotient = 2 * quotient + carry
        # 2^u X = quotient + (residue+T)/3^u, with 0<T<1/5.
        # Test both adjacent integers without multiplying two large values.
        indices = []
        if residue << u < modulus:
            indices.append(0)
        if (5 * (modulus - residue) - 1) << u < 5 * modulus:
            indices.append(1)
        if not indices:
            continue
        tail_prefix = 0
        for digit in digits[u:u + guard]:
            tail_prefix = 6 * tail_prefix + digit
        tail_scale = 6 ** guard
        den = 1 << u
        lo_tail = Fraction(tail_prefix, tail_scale)
        hi_tail = Fraction(5 * tail_prefix + 1, 5 * tail_scale)
        lo = (quotient + (residue + lo_tail) / modulus) / den
        hi = (quotient + (residue + hi_tail) / modulus) / den
        for index in indices:
            num = quotient + index
            value = Fraction(num, den)
            radius = Fraction(1, den * den)
            reduced = num % 2 == 1
            row = {"u": u, "numerator": num, "reduced": reduced,
                   "quadratic": intersection_status(lo, hi, value-radius, value+radius)}
            if reduced:
                row["ordinary_convergent"] = intersection_status(lo, hi, *convergent_interval(num, den))
            hits.append(row)
    return {"max_exponent": limit, "guard_digits": guard, "last_tested_prime": primes[limit-1],
            "last_guard_prime": primes[-1], "necessary_endpoint_hits": hits}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-exponent", type=int, default=65536)
    parser.add_argument("--guard-digits", type=int, default=24)
    args = parser.parse_args()
    if args.max_exponent < 1 or args.guard_digits < 0:
        parser.error("max-exponent must be positive and guard-digits nonnegative")
    print(json.dumps(census(args.max_exponent, args.guard_digits), indent=2))
