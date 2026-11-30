"""Check the gap-orbit certificate against a direct calculation with the primes."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

from fractions import Fraction
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys
import unittest


CHECKER = Path(__file__).resolve().parents[1] / "research/check-gap-tails.py"


class GapOrbitTest(unittest.TestCase):
    def test_modular_block_denominator_from_local_primes(self):
        output = subprocess.check_output(
            [sys.executable, "-I", "-B", str(CHECKER), "--congruence-exits"], text=True)
        self.assertIn("block=[2237, 2239, 2243, 2251, 2267], denominator > 4", output)
        self.assertIn("first=994471, endpoint=995377, L=64, "
                      "residue=32906508669028, denominator > 560580", output)
        primes = [p for p in range(994471, 998499)
                  if all(p % d for d in range(2, isqrt(p) + 1))]
        self.assertEqual(primes[64], 995377)
        residue = sum((q - p) << (63 - j)
                      for j, (p, q) in enumerate(zip(primes[:64], primes[1:65]))) % (1 << 64)
        self.assertEqual(residue, 32906508669028)
        size = 192
        partial = sum(Fraction(primes[65+j] - primes[64+j], 2 << j) for j in range(size))
        a = primes[64 + size] + 4
        upper = partial + Fraction(16 * (a*a + 2*a + 3), 1 << size)
        self.assertGreater(upper, partial)
        self.assertGreater((1 << 64) / (residue + upper), 560580)
        self.assertLess((1 << 64) / (residue + partial), 560581)

    def test_primorial_shared_prefix_and_period(self):
        output = subprocess.check_output(
            [sys.executable, "-I", "-B", str(CHECKER), "--primorial"], text=True)
        expected = [(2, 1, 1, 3, 4, 1, "1"), (3, 2, 2, 7, 9, 1, "2"),
                    (5, 6, 6, 23, 25, 2, "8/3"), (7, 30, 11, 47, 49, 8, "866/255"),
                    (11, 210, 25, 113, 121, 48, "157305295466638/56294995342131")]
        for row, (p, modulus, length, last, square, period, value) in zip(
                output.splitlines(), expected, strict=True):
            self.assertEqual(row, f"p={p} W={modulus} L={length} last={last} first_skip={square} "
                                  f"period={period} wheel={value}")

    def test_distinct_fractional_parts_from_single_prime_sum(self):
        output = subprocess.check_output(
            [sys.executable, "-I", "-B", str(CHECKER), "--orbit", "--cutoff", "10000"],
            text=True,
        )
        match = re.search(r"^orbit 10000: (\d+) distinct; endpoint clearance >= (\d+)/(\d+)$",
                          output, re.MULTILINE)
        self.assertIsNotNone(match)
        count, lower, scale = map(int, match.groups())
        primes = [n for n in range(2, 12500) if all(n % d for d in range(2, isqrt(n) + 1))]
        self.assertEqual(count, sum(p < 10000 for p in primes))

        # One dyadic approximation to S supplies every fractional part by shifting.
        numerator = 0
        for p in primes:
            numerator = 2 * numerator + p
        m = len(primes)
        denominator = 2 ** m
        fractions = [(numerator << n) % denominator for n in range(count)]
        # T_m <= 16 * sum_j (m+j+4)^2 / 2^(j+1). Enlarge each interval to
        # the width of the last one, with numerators on the common grid 2^-m.
        a = m + 4
        width = (16 * (a * a + 2 * a + 3)) << (count - 1)
        ordered = sorted(fractions)
        cyclic = ordered[1:] + [ordered[0] + denominator]
        minimum = min(y - x for x, y in zip(ordered, cyclic))
        self.assertGreater(minimum, width)
        pair = re.search(r"^all pairs 10000: circular separation > (\d+)/(\d+)$",
                         output, re.MULTILINE)
        self.assertIsNotNone(pair)
        pair_lower, pair_scale = map(int, pair.groups())
        self.assertGreater(Fraction(minimum - width, denominator), Fraction(pair_lower, pair_scale))
        self.assertLess(Fraction(minimum + width, denominator),
                        Fraction(pair_lower + 4, pair_scale))

        terminal = fractions[-1]
        separations = [abs(x - terminal) for x in fractions[:-1]]
        closest = min(min(d, denominator - d) for d in separations)
        reported = Fraction(lower, scale)
        self.assertLessEqual(reported, Fraction(closest + width, denominator))
        self.assertGreater(reported + Fraction(5, scale), Fraction(closest - width, denominator))
