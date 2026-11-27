"""Check the congruence-rule census through its command-line entry point."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

from math import isqrt
from pathlib import Path
import subprocess
import sys
import unittest


CHECKER = Path(__file__).resolve().parents[1] / "research/check-prediction-spectrum.py"


class PredictionSpectrumTest(unittest.TestCase):
    def test_symbolic_census_and_prime_counts(self):
        text = subprocess.check_output([sys.executable, "-I", "-B", str(CHECKER),
                                       "--limit", "1000"], text=True)
        self.assertIn("modulus 120: 16 eligible classes, 65536 rules, 65 distinct rates", text)
        self.assertIn("rule modulo 480: a=0, b=1/2", text)
        n = 0
        errors = {m: 0 for m in (8, 24, 144, 480)}
        for p in range(3, 1000):
            if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
                continue
            squares = {x * x % p for x in range(1, p)}
            if 2 not in squares:
                continue
            n += 1
            least = next(j for j in range(2, p) if j not in squares)
            yes = least % 4 == 3
            errors[8] += (p % 8 == 1) != yes
            errors[24] += (p % 24 in (1, 7, 17)) != yes
            # A lift is indexed among all residues in the same base class.
            lift6 = list(range(p % 24, 144, 24)).index(p % 144)
            pred144 = (lift6 != 0) if 3 not in squares else (lift6 in (0, 1, 2))
            errors[144] += pred144 != yes
            first = next((r for r in (3, 5) if r not in squares), None)
            lift4 = list(range(p % 120, 480, 120)).index(p % 480)
            pred480 = (first == 3) != (lift4 == 0) if first else lift4 == 0
            errors[480] += pred480 != yes
        for m, count in errors.items():
            self.assertIn(f"below 1000, modulus {m}: {count}/{n} errors", text)
