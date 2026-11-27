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
