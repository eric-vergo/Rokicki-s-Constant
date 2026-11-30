#!/usr/bin/env python3
"""Generate and verify finite polynomial-height exclusions for Rokicki's constant."""

# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import argparse
import itertools
import json
import math
from pathlib import Path

from consecutive_primes import primes_from


def prime_prefix(bits):
    """Return A with the true value in the closed interval [A,A+1]/2**bits."""
    primes = itertools.islice(primes_from(3), bits)
    return int(bytes(48 + (p % 4 == 3) for p in primes), 2)


def gram_schmidt(vectors):
    orthogonal = []
    norms = []
    coefficients = []
    for row in vectors:
        residual = row.copy()
        projections = []
        for direction, norm in zip(orthogonal, norms):
            mu = sum(a * b for a, b in zip(residual, direction)) / norm
            projections.append(mu)
            residual = [a - mu * b for a, b in zip(residual, direction)]
        norm = sum(a * a for a in residual)
        if not math.isfinite(norm) or norm == 0:
            raise ArithmeticError("the generator lost rank in its floating approximation")
        orthogonal.append(residual)
        norms.append(norm)
        coefficients.append(projections)
    return norms, coefficients


def reduce_rows(rows, powers, scale):
    """Shorten simultaneous approximation vectors; the verifier never calls this routine."""
    vectors = [[row[0], *(scale * r - row[0] * x for r, x in zip(row[1:], powers))]
               for row in rows]
    shift = max(0, max(abs(v).bit_length() for row in vectors for v in row) - 49)
    approx = [[float(v >> shift) for v in row] for row in vectors]
    norms, mu = gram_schmidt(approx)
    k = 1
    while k < len(rows):
        for j in reversed(range(k)):
            a = round(mu[k][j])
            if a:
                rows[k] = [x - a * y for x, y in zip(rows[k], rows[j])]
                approx[k] = [x - a * y for x, y in zip(approx[k], approx[j])]
                for i in range(j):
                    mu[k][i] -= a * mu[j][i]
                mu[k][j] -= a
        if norms[k] >= (0.75 - mu[k][k-1]**2) * norms[k-1]:
            k += 1
        else:
            rows[k], rows[k-1] = rows[k-1], rows[k]
            approx[k], approx[k-1] = approx[k-1], approx[k]
            # Updating only the two affected Gram-Schmidt directions would suffice.
            # Recomputing them keeps the heuristic independent of exact output checks.
            norms, mu = gram_schmidt(approx)
            k = max(1, k - 1)


def generate(bits, degree, prefix):
    # Move through scales incrementally to keep the floating reductions well conditioned.
    powers = [prefix**j >> (bits * (j-1)) for j in range(1, degree + 1)]
    rows = [[int(i == j) for j in range(degree + 1)] for i in range(degree + 1)]
    for start in range(0, bits, 8):
        precision = min(bits, start + 8)
        reduce_rows(rows, [v >> (bits - precision) for v in powers], 1 << precision)
    return sorted(abs(row[0]) for row in rows)


def determinant(matrix):
    """Fraction-free elimination, verifying exact division at each step."""
    table = [row.copy() for row in matrix]
    n = len(table)
    sign = previous = 1
    for k in range(n - 1):
        pivot_row = next((i for i in range(k, n) if table[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            table[k], table[pivot_row] = table[pivot_row], table[k]
            sign = -sign
        pivot = table[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                value = table[i][j] * pivot - table[i][k] * table[k][j]
                quotient, remainder = divmod(value, previous)
                if remainder:
                    raise ArithmeticError("inexact division in the determinant certificate")
                table[i][j] = quotient
        previous = pivot
    return sign * table[-1][-1]


def verify_rows(prefix, bits, multipliers):
    """Return exact certified maximum height and determinant for the closed dyadic interval."""
    degree = len(multipliers) - 1
    denominator = 1 << (bits * degree)
    lower = [prefix**j << (bits * (degree - j)) for j in range(1, degree + 1)]
    upper = [(prefix + 1)**j << (bits * (degree - j)) for j in range(1, degree + 1)]
    rows = []
    max_error = 0
    for q in multipliers:
        row = [q]
        error = 0
        for lo, hi in zip(lower, upper):
            r = (q * (lo + hi) + denominator) // (2 * denominator)
            row.append(r)
            error += max(abs(q * lo - r * denominator), abs(q * hi - r * denominator))
        max_error = max(max_error, error)
        rows.append(row)
    det = determinant(rows)
    if det == 0:
        raise ValueError("the simultaneous approximation rows are linearly dependent")
    if max_error == 0:
        raise ValueError("the interval error unexpectedly vanished")
    return (denominator - 1) // max_error, det


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    build = commands.add_parser("generate", help="produce a witness and verify it exactly")
    build.add_argument("--bits", type=int, required=True)
    build.add_argument("--degree", type=int, required=True)
    build.add_argument("--output", type=Path, required=True)
    check = commands.add_parser("verify", help="verify witnesses using only exact integer arithmetic")
    check.add_argument("files", type=Path, nargs="+")
    args = parser.parse_args()
    if args.action == "generate":
        if args.bits < 1 or args.degree < 1:
            parser.error("bits and degree must be positive")
        prefix = prime_prefix(args.bits)
        multipliers = generate(args.bits, args.degree, prefix)
        height, det = verify_rows(prefix, args.bits, multipliers)
        if height < 1:
            parser.error("these multipliers certify no positive coefficient height")
        exponent = len(str(height)) - 1
        witness = {"bits": args.bits, "degree": args.degree, "height_exponent": exponent,
                   "multipliers_hex": [hex(q) for q in multipliers]}
        args.output.write_text(json.dumps(witness, indent=2) + "\n")
        print(f"degree {args.degree}, max height 10^{exponent}, determinant {det}")
    else:
        prefixes = {}
        for path in args.files:
            witness = json.loads(path.read_text())
            bits, degree, exponent = (witness[k] for k in ("bits", "degree", "height_exponent"))
            multipliers = [int(x, 16) for x in witness["multipliers_hex"]]
            if bits < 1 or degree < 1 or exponent < 0 or len(multipliers) != degree + 1:
                parser.error(f"invalid dimensions or height in {path}")
            if bits not in prefixes:
                prefixes[bits] = prime_prefix(bits)
            height, det = verify_rows(prefixes[bits], bits, multipliers)
            if height < 10**exponent:
                parser.error(f"row errors do not justify 10^{exponent} in {path}")
            print(f"degree {degree}, max height 10^{exponent}, determinant {det}")


if __name__ == "__main__":
    main()
