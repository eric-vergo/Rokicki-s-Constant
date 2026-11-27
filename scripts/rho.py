#!/usr/bin/env python3
"""Rokicki's constant rho, with certified decimal bounds.

A362583(n) = the integer whose binary digits are, for the odd primes
3 = p_2, p_3, ..., p_n in order, the bit [p_k == 3 (mod 4)].
Hence A362583(n) / 2^(n-1) is the binary fraction 0.b_2 b_3 ... b_n and

    rho := lim_{n->oo} A362583(n) / 2^(n-1)
         = sum_{k>=2} [p_k == 3 (mod 4)] * 2^(-(k-1)).

Rigor. With r_N = A362583(N) / 2^(N-1) the tail after p_N is a binary fraction
0.0...0 b_{N+1} b_{N+2} ... (N-1 leading zeros). Both residue classes mod 4 contain
infinitely many primes (Dirichlet), so the tail has infinitely many 1s and infinitely many
0s, and therefore

    r_N < rho < r_N + 2^-(N-1)        (strict on both sides).

All bounds below are computed from this open interval with exact rational arithmetic
(fractions.Fraction, integer floor/ceiling); no floating point enters a certified claim.

* "rho >= L" and "rho < U" are the interval endpoints rounded outward to DIGITS decimals
  (L rounded down, U rounded up).
* The certified truncated prefix is the longest decimal string that every number of the
  open interval begins with, so it is a correct prefix of rho.
* The certified rounding is the largest D for which every number of the interval rounds to
  the same D-decimal value (round half up; rho is irrational, so ties never occur).
* A decimal grid point strictly inside the interval witnesses the first uncertified
  truncated decimal place. Rounding to nearest has a different set of boundaries.

Usage:  python3 scripts/rho.py [number_of_primes] [decimal_digits] [--json]

Dependencies: Python 3 standard library only.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
"""
import argparse
import json
import math
import sys
from fractions import Fraction

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

N = 400
DIGITS = 60


def first_primes(n):
    """The first n primes p_1 = 2, ..., p_n, by a sieve of Eratosthenes."""
    if n <= 0:
        return []
    # Rosser: p_n < n (ln n + ln ln n) for n >= 6.
    m = max(n, 6)
    limit = int(m * (math.log(m) + math.log(math.log(m)))) + 10
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = bytes(len(range(p * p, limit + 1, p)))
    primes = [i for i, f in enumerate(flags) if f]
    return primes[:n]


def prime(k):
    """The k-th prime p_k (p_1 = 2)."""
    return first_primes(k)[k - 1]


def a362583(n):
    """A362583(n): the bits [p_k == 3 (mod 4)] for k = 2..n, read as a binary integer."""
    if n < 2:
        return 0
    bits = "".join("1" if p & 3 == 3 else "0" for p in first_primes(n)[1:])
    return int(bits, 2)


def rho_partial(n):
    """Exact rational partial sum using the first n primes (p_2..p_n)."""
    return Fraction(a362583(n), 2 ** (n - 1))


def floor_scaled(x, d):
    """floor(x * 10^d) for a Fraction x."""
    return (x.numerator * 10 ** d) // x.denominator


def ceil_scaled(x, d):
    """ceil(x * 10^d) for a Fraction x."""
    return -((-x.numerator * 10 ** d) // x.denominator)


def decimal_string(k, d):
    """The decimal k / 10^d (k >= 0) written with exactly d digits after the point."""
    s = str(k).rjust(d + 1, "0")
    return s if d == 0 else s[:-d] + "." + s[-d:]


def truncation_is_certified(lo, hi, d):
    """Whether floor(x 10^d) is the same for every x in the open interval (lo, hi)."""
    return floor_scaled(lo, d) == ceil_scaled(hi, d) - 1


def rounding_is_certified(lo, hi, d):
    """Whether round-half-up to d decimals is the same for every x in (lo, hi)."""
    half = Fraction(1, 2 * 10 ** d)
    return truncation_is_certified(lo + half, hi + half, d)


def certify(lo, hi):
    """Certified decimal information about every x with lo < x < hi (Fractions, lo < hi).

    Returns a dict with the longest certified truncated prefix, the largest certified
    rounding, and a decimal grid point inside the interval."""
    d = 0
    while truncation_is_certified(lo, hi, d + 1):
        d += 1
    # Truncation at d + 1 decimals fails, so the grid point k / 10^(d+1) with
    # k = ceil(hi 10^(d+1)) - 1 lies strictly inside (lo, hi).
    nxt = d + 1
    boundary = ceil_scaled(hi, nxt) - 1
    # Rounding to e decimals can be certified only if the interval is no longer than the
    # spacing 10^-e of the rounding midpoints; it may succeed beyond d (an interval
    # straddling 0.7 certifies the rounding 0.7000 but no truncated decimal), and success
    # is not monotone in e, so every admissible e is tried.
    e_max = 0
    while Fraction(1, 10 ** (e_max + 1)) >= hi - lo:
        e_max += 1
    r = max((e for e in range(e_max + 1) if rounding_is_certified(lo, hi, e)), default=None)
    out = {
        "truncated_digits": d,
        "truncated_prefix": decimal_string(floor_scaled(lo, d), d),
        "prefix_boundary": decimal_string(boundary, nxt),
        "prefix_boundary_digits": nxt,
    }
    if r is not None:
        half = Fraction(1, 2 * 10 ** r)
        out["rounded_digits"] = r
        out["rounded_value"] = decimal_string(floor_scaled(lo + half, r), r)
    return out


def enclosure(n):
    """(lo, hi) with lo < rho < hi, from the primes p_2..p_n."""
    lo = rho_partial(n)
    return lo, lo + Fraction(1, 2 ** (n - 1))


def parse_args(argv):
    ap = argparse.ArgumentParser(
        description="Rokicki's constant rho with exact, outward-rounded decimal bounds.")
    ap.add_argument("number_of_primes", nargs="?", type=int, default=N,
                    help="use the primes p_2..p_N (default %(default)s)")
    ap.add_argument("decimal_digits", nargs="?", type=int, default=DIGITS,
                    help="decimals printed for the outward bounds (default %(default)s)")
    ap.add_argument("--json", action="store_true", help="print one JSON object instead")
    args = ap.parse_args(argv)
    if args.number_of_primes < 2:
        ap.error("number_of_primes must be at least 2")
    if args.decimal_digits < 0:
        ap.error("decimal_digits must be non-negative")
    return args


def main(argv=None):
    args = parse_args(sys.argv[1:] if argv is None else argv)
    n, digits = args.number_of_primes, args.decimal_digits
    lo, hi = enclosure(n)
    lower = decimal_string(floor_scaled(lo, digits), digits)
    upper = decimal_string(ceil_scaled(hi, digits), digits)
    cert = certify(lo, hi)
    primes = first_primes(max(n, 60))
    if args.json:
        print(json.dumps({
            "number_of_primes": n,
            "last_prime": primes[n - 1],
            "numerator": str(a362583(n)),
            "denominator_log2": n - 1,
            "statement": "numerator/2^denominator_log2 < rho < (numerator+1)/2^denominator_log2",
            "decimal_digits": digits,
            "lower": lower,
            "upper": upper,
            **cert,
        }, indent=1))
        return 0
    # check against OEIS data
    print("a(2..12) =", [a362583(k) for k in range(2, 13)])
    print(f"using primes p_2..p_{n} (p_{n} = {primes[n - 1]}):")
    print(f"  rho >= {lower}")
    print(f"  rho <  {upper}")
    print(f"  certified prefix ({cert['truncated_digits']} decimals): "
          f"{cert['truncated_prefix']}")
    if "rounded_digits" in cert:
        print(f"  certified rounding to {cert['rounded_digits']} decimals: "
              f"{cert['rounded_value']}")
    print(f"  prefix boundary inside the enclosure: {cert['prefix_boundary']}")
    bits = "".join("1" if p % 4 == 3 else "0" for p in primes[1:60])
    print("binary expansion: 0." + bits + "...")
    for k in (10, 20, 30, 40):
        print(f"  a({k})/2^{k-1} = {float(rho_partial(k)):.12f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
