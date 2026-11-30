"""Test the base-six dyadic census against independent rational arithmetic."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import json
import math
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

CLI = Path(__file__).resolve().parents[1] / "scripts/base_six_dyadic.py"


def convergents(x):
    p0, p1, q0, q1 = 0, 1, 1, 0
    a, b = x.numerator, x.denominator
    while b:
        h, r = divmod(a, b)
        p0, p1, q0, q1 = p1, h*p1+p0, q1, h*q1+q0
        yield Fraction(p1, q1)
        a, b = b, r


class BaseSixDyadicTest(unittest.TestCase):
    def test_grid_neighbors_and_ordinary_cf(self):
        limit, guard = 48, 16
        command = [sys.executable, "-B", str(CLI), "--max-exponent", str(limit),
                   "--guard-digits", str(guard)]
        actual = json.loads(subprocess.check_output(command, text=True))
        primes = [n for n in range(3, 1000, 2)
                  if all(n % d for d in range(2, math.isqrt(n)+1))][:limit+guard]
        digits = [int(p % 4 == 3) for p in primes]
        lo = sum((Fraction(d, 6**j) for j, d in enumerate(digits, 1)), Fraction(0))
        hi = lo + Fraction(1, 5*6**len(digits))
        common = set()
        for left, right in zip(convergents(lo), convergents(hi)):
            if left != right:
                break
            common.add(left)
        self.assertGreater(max(q.denominator for q in common), 2**limit)
        expected = []
        for u in range(1, limit+1):
            Q = 2**u
            prefix = sum(d*6**j for j, d in enumerate(reversed(digits[:u])))
            coarse_lo = Fraction(prefix, 6**u)
            coarse_hi = coarse_lo + Fraction(1, 5*6**u)
            for numerator in range(int(Q*coarse_lo)-1, int(Q*coarse_hi)+2):
                value = Fraction(numerator, Q)
                low, high = value-Fraction(1, Q*Q), value+Fraction(1, Q*Q)
                if high <= coarse_lo or coarse_hi <= low:
                    continue
                self.assertTrue(low <= lo <= hi <= high or hi <= low or high <= lo)
                row = {"u": u, "numerator": numerator, "reduced": value.denominator == Q,
                       "quadratic": "yes" if low <= lo and hi <= high else "no"}
                if row["reduced"]:
                    row["ordinary_convergent"] = "yes" if value in common else "no"
                expected.append(row)
        self.assertEqual(actual["necessary_endpoint_hits"], expected)
        self.assertEqual(actual["last_guard_prime"], primes[-1])

    def test_six_digit_hand_check(self):
        report = json.loads(subprocess.check_output(
            [sys.executable, "-B", str(CLI), "--max-exponent", "6", "--guard-digits", "0"], text=True))
        self.assertEqual(report["necessary_endpoint_hits"], [
            {"u": 1, "numerator": 0, "reduced": False, "quadratic": "yes"},
            {"u": 6, "numerator": 11, "reduced": True, "quadratic": "yes",
             "ordinary_convergent": "no"}])
