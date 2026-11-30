#!/usr/bin/env python3
"""Verify a continued-fraction prefix against fresh prime digits and test denominator growth."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import argparse
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from consecutive_primes import primes_from


def verify(bits, coefficients, exclusion=None, two_adic=False, shifts=()):
    if not coefficients or coefficients[0] != 0 or any(a < 1 for a in coefficients[1:]):
        raise ValueError("expected a nonempty simple continued fraction beginning with zero")
    if exclusion is not None:
        start, t_exclusion = exclusion
        if not 0 <= start < len(coefficients) - 1 or t_exclusion < 1:
            raise ValueError("exclusion needs 0 <= start < final index and a positive exponent denominator")
    primes = itertools.islice(primes_from(3, segment=65536), bits)
    digits = bytearray()
    for prime in primes:
        digits.append(ord("1") if prime % 4 == 3 else ord("0"))
    numerator = int(digits, 2)
    denominator = 1 << bits
    hits = {t: [] for t in (2, 4, 10, 20, 100)}
    valuation_hits = {t: {"numerator": [], "denominator": []} for t in hits}
    shifted_hits = {s: {t: [] for t in hits} for s in shifts}
    shifted_only = {t: [] for t in hits}
    prev_p, p, prev_q, q = 1, 0, 0, 1
    for k, a in enumerate(coefficients[1:], 1):
        if exclusion is not None and k - 1 == start:
            q_start = q
        next_q = a * q + prev_q
        for t, indices in hits.items():
            # next_q / q <= a + 1. Most comparisons need only the integer bit lengths.
            if q > 1 and t * (a + 1).bit_length() > q.bit_length() - 1:
                if next_q ** t > q ** (t + 1):
                    indices.append(k - 1)
        prev_p, p, prev_q, q = p, a * p + prev_p, q, next_q

        if shifts and q > 1:
            threshold = (q - 1).bit_length()
            matched = set()
            for shift, families in shifted_hits.items():
                entry = abs(p + shift * q)
                if not entry or entry & 1:
                    continue
                valuation = (entry & -entry).bit_length() - 1
                for t, indices in families.items():
                    if t * valuation >= threshold:
                        indices.append(k)
                        matched.add(t)
            if matched:
                even_entry = p if p % 2 == 0 else q
                old_valuation = (even_entry & -even_entry).bit_length() - 1
                for t in matched:
                    if t * old_valuation < threshold:
                        shifted_only[t].append(k)

        if two_adic and q > 1:
            if not p & 1:
                side, entry = "numerator", p
            elif not q & 1:
                side, entry = "denominator", q
            else:
                continue
            valuation = (entry & -entry).bit_length() - 1
            threshold = (q - 1).bit_length()
            for t, families in valuation_hits.items():
                if t * valuation >= threshold:
                    families[side].append(k)

    # The given prefix corresponds to all irrational points strictly between these endpoints.
    lower, upper = sorted((Fraction(p, q), Fraction(p + prev_p, q + prev_q)))
    if lower > Fraction(numerator, denominator) or Fraction(numerator + 1, denominator) > upper:
        raise ValueError("the continued-fraction cylinder fails to enclose the prime-digit interval")

    # Invert x = (p*t + prev_p) / (q*t + prev_q) at each endpoint.
    following = []
    for v in (numerator, numerator + 1):
        divisor = v * q - p * denominator
        following.append((prev_p * denominator - v * prev_q) // divisor if divisor else None)
    result = {
        "bits": bits,
        "last_prime": prime,
        "certified_quotients": len(coefficients),
        "largest_quotient": max(coefficients),
        "largest_index": coefficients.index(max(coefficients)),
        "next_complete_quotient_floors_at_endpoints": following,
        "growth_tests": [
            {"inverse_epsilon": t, "count": len(ks), "last_index": ks[-1] if ks else None}
            for t, ks in hits.items()
        ],
    }
    if two_adic:
        result["two_adic_tests"] = [
            {"inverse_epsilon": t, **{
                side: {"count": len(indices), "last_index": indices[-1] if indices else None}
                for side, indices in families.items()
            }} for t, families in valuation_hits.items()
        ]
    if shifts:
        result["shifted_numerator_tests"] = [
            {"shift": shift, "thresholds": [
                {"inverse_epsilon": t, "count": len(indices),
                 "last_index": indices[-1] if indices else None}
                for t, indices in families.items()]}
            for shift, families in shifted_hits.items()]
        result["shifted_only_tests"] = [
            {"inverse_epsilon": t, "count": len(indices),
             "last_index": indices[-1] if indices else None}
            for t, indices in shifted_only.items()]
    if exclusion is not None:
        # For q_k <= Q < q_{k+1}, the error |Q*rho-A| is at least the
        # k-th convergent error, which is greater than 1/(q_{k+1}+q_k).
        factor = max(coefficients[start + 1:]) + 2
        result["denominator_exclusion"] = {
            "first_index": start, "end_index_exclusive": len(coefficients) - 1,
            "first_denominator_bits": q_start.bit_length(), "end_denominator_bits": q.bit_length(),
            "inverse_epsilon": t_exclusion, "factor": factor,
            "established": factor ** t_exclusion <= q_start,
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", type=int, help="number of odd-prime digits")
    parser.add_argument("file", type=Path, help="whitespace-separated partial quotients")
    parser.add_argument("--exclude", nargs=2, type=int, metavar=("START_INDEX", "T"),
                        help="check the bound Q^(-2-1/T) from q_START_INDEX up to the final denominator")
    parser.add_argument("--two-adic", action="store_true",
                        help="count convergents with 2^(t*v2(p*q)) >= q for fixed t and q > 1")
    parser.add_argument("--shifts", nargs="+", type=int, default=(), metavar="S",
                        help="test 2^(t*v2(p+S*q)) >= q at each fixed integer shift S")
    args = parser.parse_args()
    if args.bits < 1:
        parser.error("bits must be positive")
    try:
        coefficients = [int(a) for a in args.file.read_text().split()]
        result = verify(args.bits, coefficients, args.exclude, args.two_adic, args.shifts)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
