#!/usr/bin/env python3
"""Checks of `scripts/rho.py` with exact fractions.

Every printed bound must be a true bound: the printed lower bound at most rho, the printed upper
bound above rho. Rho is enclosed here independently of the script's rounding, by an exact partial
sum over many more primes, computed from a sieve of Eratosthenes rather than from SymPy. The
decimal values of rho stated in the README, the blueprint and the Lean docstrings must be
truncations of rho.

Usage:  python3 scripts/test_rho.py
Needs SymPy, as `scripts/rho.py` does.
"""
import contextlib
import io
import pathlib
import sys
import unittest
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import rho  # noqa: E402
from rho_text import REFERENCES, parse_output, references  # noqa: E402

# The number of primes p_2..p_M used for the reference enclosure of rho.
M = 3000


def odd_primes(count):
    """The first `count` odd primes, by a sieve of Eratosthenes."""
    limit = 64
    while True:
        sieve = bytearray([1]) * (limit + 1)
        sieve[0:2] = b"\x00\x00"
        for i in range(2, int(limit ** 0.5) + 1):
            if sieve[i]:
                sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
        found = [p for p in range(3, limit + 1, 2) if sieve[p]]
        if len(found) >= count:
            return found[:count]
        limit *= 2


def reference_enclosure(m):
    """Exact (lo, hi) with lo <= rho < hi, from the odd primes p_2..p_m."""
    num = 0
    for p in odd_primes(m - 1):
        num = 2 * num + (p % 4 == 3)
    lo = Fraction(num, 2 ** (m - 1))
    return lo, lo + Fraction(1, 2 ** (m - 1))


LO, HI = reference_enclosure(M)


def is_true_lower(text):
    """The printed lower bound is at most rho (rho >= LO)."""
    return Fraction(text) <= LO


def is_true_upper(text):
    """The printed strict upper bound is above rho (rho < HI)."""
    return Fraction(text) >= HI


def is_truncation(text):
    """`text` is the decimal expansion of rho cut off after its last digit."""
    places = len(text.split(".")[1])
    value = Fraction(text)
    return value <= LO and HI <= value + Fraction(1, 10 ** places)


def determined_places(lower, upper):
    """The largest j such that every x with lower <= x < upper has the same first j decimal places,
    0 if there is none: the cell [t, t + 10^-j) of the j-place grid that contains `lower` also
    contains every number below `upper`."""
    places = len(lower.split(".")[1]) if "." in lower else 0
    lo, hi = Fraction(lower), Fraction(upper)
    best = 0
    for j in range(1, places + 1):
        cell_end = Fraction(int(lo * 10 ** j) + 1, 10 ** j)
        if hi <= cell_end:
            best = j
    return best


def run_main(*args):
    """The text that `rho.main` prints for the command-line arguments `args`."""
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        rho.main(["rho.py", *map(str, args)])
    return out.getvalue()


class TestRho(unittest.TestCase):
    def assert_longest_truncation(self, lower, upper, value):
        """`value` is a truncation of rho with as many decimal places as the printed bounds
        determine, and empty when they determine none."""
        j = determined_places(lower, upper)
        if j == 0:
            self.assertEqual(value, "")
            return
        self.assertTrue(is_truncation(value), f"rho = {value}... is false")
        self.assertEqual(len(value.split(".")[1]), j, f"rho = {value}... from {lower}, {upper}")

    def test_partial_sums_agree_with_the_sieve(self):
        primes = odd_primes(200)
        for n in (2, 3, 12, 70, 201):
            bits = "".join("1" if p % 4 == 3 else "0" for p in primes[: n - 1])
            self.assertEqual(rho.a362583(n), int(bits, 2))

    def test_oeis_terms(self):
        # OEIS A362583, a(2..12)
        self.assertEqual(
            [rho.a362583(n) for n in range(2, 13)],
            [1, 2, 5, 11, 22, 44, 89, 179, 358, 717, 1434],
        )

    def test_printed_bounds_are_true(self):
        cases = [(70, 5), (400, 60), (400, 130), (2, 0), (2, 3), (10, 1)]
        cases += [(n, d) for n in (5, 20, 33, 64, 100, 150) for d in range(0, 50, 7)]
        for n, places in cases:
            with self.subTest(n=n, places=places):
                lower, upper, value = rho.bounds(n, places)
                self.assertTrue(is_true_lower(lower), f"rho >= {lower} is false")
                self.assertTrue(is_true_upper(upper), f"rho < {upper} is false")
                self.assertLess(Fraction(lower), Fraction(upper))
                self.assert_longest_truncation(lower, upper, value)

    def test_default_run(self):
        lower, upper, value = rho.bounds(400, 60)
        self.assertEqual(len(lower.split(".")[1]), 60)
        self.assertNotEqual(lower, upper)
        # 2^-399 < 10^-120, so the two bounds differ only in their last places
        self.assertTrue(value.startswith("0.70040013796579773"))
        # the upper bound is lower + 10^-60, so the lower bound is itself the truncation
        self.assertEqual(Fraction(upper) - Fraction(lower), Fraction(1, 10 ** 60))
        self.assertEqual(value, lower)

    def test_printed_output(self):
        primes = odd_primes(399)
        binary = "".join("1" if p % 4 == 3 else "0" for p in primes[:59])
        cases = [(), (70, 5), (400, 60), (2, 0), (2, 3), (5, 0), (10, 1), (33, 14), (150, 49)]
        for args in cases:
            with self.subTest(args=args):
                n = args[0] if args else 400
                lower, upper, value, terms, sums = parse_output(
                    run_main(*args), n, primes[n - 2], binary
                )
                self.assertTrue(is_true_lower(lower), f"rho >= {lower} is false")
                self.assertTrue(is_true_upper(upper), f"rho < {upper} is false")
                if value is not None:
                    self.assertIn(".", value, "the line rho = ... has no decimal places")
                self.assert_longest_truncation(lower, upper, value or "")
                self.assertEqual(terms, "1, 2, 5, 11, 22, 44, 89, 179, 358, 717, 1434")
                self.assertEqual(sorted(sums), [10, 20, 30, 40])
                for k, digits in sums.items():
                    bits = "".join("1" if p % 4 == 3 else "0" for p in primes[: k - 1])
                    exact = Fraction(int(bits, 2), 2 ** (k - 1))
                    self.assertEqual(Fraction(digits), exact, f"a({k})/2^{k - 1} = {digits}")

    def test_usage(self):
        for args in (("x",), ("70", "x"), ("1",), ("70", "-1"), ("7.5",)):
            with self.subTest(args=args), self.assertRaises(SystemExit) as stop:
                run_main(*args)
            self.assertTrue(str(stop.exception.code).startswith("usage: rho.py"))

    def test_exact_partial_sums(self):
        for k in (10, 20, 30, 40):
            self.assertEqual(Fraction(rho.exact_decimal(rho.rho_partial(k))), rho.rho_partial(k))

    def test_stated_values_are_truncations(self):
        bits = "".join("1" if p % 4 == 3 else "0" for p in odd_primes(10))
        for name, contexts in REFERENCES.items():
            with self.subTest(file=name):
                text = (ROOT / name).read_text(encoding="utf-8")
                for value, binary in references(text, contexts):
                    with self.subTest(value=value):
                        if binary:
                            self.assertEqual(value, "0." + bits)
                        else:
                            self.assertTrue(is_truncation(value), f"{name}: false prefix {value}")


if __name__ == "__main__":
    unittest.main()
