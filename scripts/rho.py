#!/usr/bin/env python3
"""Rokicki's constant rho: a numerical enclosure, independent of the Lean development.

A362583(n) = the integer whose binary digits are, for the odd primes
3 = p_2, p_3, ..., p_n in order, the bit [p_k == 3 (mod 4)].
Hence A362583(n) / 2^(n-1) is the binary fraction 0.b_2 b_3 ... b_n and

    rho := lim_{n->oo} A362583(n) / 2^(n-1)
         = sum_{k>=2} [p_k == 3 (mod 4)] * 2^(-(k-1)).

The partial sum r_n = A362583(n) / 2^(n-1) is computed exactly, as a fraction. The tail
sum_{k>n} b_k 2^(-(k-1)) is at least 0 and less than 2^(-(n-1)) (not every b_k is 1), so

    r_n <= rho < r_n + 2^(-(n-1)).

The printed bounds are these exact endpoints rounded outward to the requested number of decimal
places: the lower one down, the upper one up. Each printed bound is checked against the exact
endpoint with fractions before it is printed. The printed value of rho is the lower bound cut off
after as many places as the two bounds determine (see `truncation`), so it is the decimal
expansion of rho cut off after its last digit.

This is a numerical check only: the Lean development proves that rho is irrational and proves
nothing about its decimal digits.

Usage:  python3 scripts/rho.py [number_of_primes] [decimal_places]
Needs SymPy (for the primes), which installs mpmath.
"""
import sys
from fractions import Fraction

from sympy import prime, primerange


def a362583(n):
    """A362583(n): the bits [p_k == 3 (mod 4)] for k = 2..n, read as a binary integer."""
    c = 0
    for k in range(2, n + 1):
        c = (c << 1) + (prime(k) & 3 == 3)
    return c


def rho_partial(n):
    """Exact rational partial sum using the primes p_2..p_n."""
    return Fraction(a362583(n), 2 ** (n - 1))


def enclosure(n):
    """Exact endpoints (lo, hi) with lo <= rho < hi, from the primes p_2..p_n."""
    lo = rho_partial(n)
    return lo, lo + Fraction(1, 2 ** (n - 1))


def decimal(x, places, up):
    """The decimal string of the fraction x >= 0 with `places` digits after the point, rounded
    down (or up, with `up`), and the exact value of that string."""
    scale = 10 ** places
    q, r = divmod(x.numerator * scale, x.denominator)
    if up and r:
        q += 1
    whole, frac = divmod(q, scale)
    text = f"{whole}.{frac:0{places}d}" if places > 0 else f"{whole}"
    return text, Fraction(q, scale)


def exact_decimal(x):
    """The finite decimal expansion of a fraction whose denominator is a power of two."""
    places = x.denominator.bit_length() - 1
    assert x.denominator == 1 << places, "the denominator is not a power of two"
    text, value = decimal(x, places, up=False)
    assert value == x
    return text


def truncation(lower, lower_value, upper_value, places):
    """The decimal expansion of rho cut off after as many places as the bounds determine.

    Given lower_value <= rho < upper_value, where `lower` is the string of lower_value with
    `places` decimal places, this is `lower` cut off after the largest j <= places for which
    lower_value and upper_value lie in one cell of the j-place grid: with t = lower_value rounded
    down to j places, upper_value <= t + 10^-j. Then t <= lower_value <= rho < upper_value <= t +
    10^-j, so t is rho rounded down to j places, which is `lower` cut off after j places (`lower`
    has `places` >= j places and is exact). If the grid cell of j places works, so does the
    coarser cell of fewer places that contains it, so the largest j is found by trying the places
    from the finest down. When upper_value = lower_value + 10^-places, j = places and the value
    is `lower` itself. The result is empty when no decimal place is determined."""
    scale = 10 ** places
    low, high = lower_value * scale, upper_value * scale  # integers
    assert low.denominator == 1 and high.denominator == 1
    for j in range(places, 0, -1):
        cell = 10 ** (places - j)
        if (low.numerator // cell + 1) * cell >= high.numerator:
            return lower[: lower.index(".") + 1 + j]
    return ""


def bounds(n, places):
    """The printed lower bound, upper bound and cut-off value of rho, from the primes p_2..p_n.

    Raises AssertionError unless lower <= lo and hi <= upper for the exact enclosure [lo, hi)."""
    lo, hi = enclosure(n)
    lower, lower_value = decimal(lo, places, up=False)
    upper, upper_value = decimal(hi, places, up=True)
    assert Fraction(lower) == lower_value and Fraction(upper) == upper_value
    assert lower_value <= lo, "the printed lower bound is above the exact lower end"
    assert hi <= upper_value, "the printed upper bound is below the exact upper end"
    return lower, upper, truncation(lower, lower_value, upper_value, places)


def main(argv):
    try:
        n = int(argv[1]) if len(argv) > 1 else 400
        places = int(argv[2]) if len(argv) > 2 else 60
    except ValueError:
        n = places = -1
    if n < 2 or places < 0:
        sys.exit("usage: rho.py [number_of_primes >= 2] [decimal_places >= 0]")
    # to compare with the data of OEIS A362583
    print("a(2..12) =", [a362583(k) for k in range(2, 13)])
    lower, upper, value = bounds(n, places)
    print(f"using primes p_2..p_{n} (p_{n} = {prime(n)}):")
    print(f"  rho >= {lower}")
    print(f"  rho <  {upper}")
    if value:
        print(f"  rho =  {value}...")
    bits = "".join("1" if p % 4 == 3 else "0" for p in primerange(3, prime(60) + 1))
    print("binary expansion: 0." + bits + "...")
    for k in (10, 20, 30, 40):
        print(f"  a({k})/2^{k - 1} = {exact_decimal(rho_partial(k))}")


if __name__ == "__main__":
    main(sys.argv)
