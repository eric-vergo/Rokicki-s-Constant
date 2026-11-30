"""Check the independent continued-fraction certificate at the command line."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

CHECKER = Path(__file__).resolve().parents[1] / "research/check-cf.py"


class ContinuedFractionCertificateTest(unittest.TestCase):
    def test_prime_intervals_through_producer_and_checker(self):
        producer = CHECKER.parents[1] / "scripts/transcendence_evidence.py"
        with tempfile.TemporaryDirectory() as directory:
            for bits, expected in [(1, [0, 1]), (5, [0, 1, 2])]:
                with self.subTest(bits=bits):
                    command = [sys.executable, "-B", str(producer), "cf", "--N", str(bits),
                               "--jobs", "1", "--cache", directory]
                    subprocess.run(command, capture_output=True, text=True, check=True)
                    file = Path(directory) / f"rho_cf_N{bits}.txt"
                    self.assertEqual([int(x) for x in file.read_text().split()], expected)
                    audit = [sys.executable, "-I", "-B", str(CHECKER), str(bits), str(file)]
                    result = json.loads(subprocess.check_output(audit, text=True))
                    self.assertEqual(result["certified_quotients"], len(expected))

    def test_denominator_exclusion_by_exhaustion(self):
        coefficients = [0, 1, 2, 2, 1, 24, 3, 2, 3]
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "quotients.txt"
            file.write_text(" ".join(map(str, coefficients)))
            command = [sys.executable, "-I", "-B", str(CHECKER), "30", str(file), "--exclude"]
            for start, expected in [(3, False), (5, True)]:
                result = json.loads(subprocess.check_output(command + [str(start), "1"], text=True))
                self.assertEqual(result["denominator_exclusion"]["established"], expected)

        odd_primes = [n for n in range(3, 150, 2) if all(n % d for d in range(2, math.isqrt(n) + 1))]
        prefix = int("".join(str(int(p % 4 == 3)) for p in odd_primes[:30]), 2)
        denominators = [1, 1]
        for digit in coefficients[2:]:
            denominators.append(digit * denominators[-1] + denominators[-2])
        scale = 1 << 30
        for q in range(denominators[5], denominators[-1]):
            remainder = (q * prefix) % scale
            # Distance from the whole enclosure, scaled by q, to either neighboring integer.
            gap = min(remainder, scale - remainder - q)
            self.assertGreater(gap * q ** 2, scale)

    def test_two_adic_census_of_reduced_convergents(self):
        coefficients = [0, 1, 2, 2, 1, 24, 3, 2, 3]
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "quotients.txt"
            file.write_text(" ".join(map(str, coefficients)))
            command = [sys.executable, "-I", "-B", str(CHECKER), "30", str(file), "--two-adic",
                       "--shifts", "-2", "-1", "0", "1", "2"]
            result = json.loads(subprocess.check_output(command, text=True))
        from fractions import Fraction
        convergents = []
        for k in range(len(coefficients)):
            value = Fraction(coefficients[k])
            for a in reversed(coefficients[:k]):
                value = a + 1 / value
            convergents.append(value)
        for row in result["two_adic_tests"]:
            for side in ("numerator", "denominator"):
                indices = []
                for k, r in enumerate(convergents):
                    if r.denominator <= 1:
                        continue
                    entry = getattr(r, side)
                    valuation = 0
                    while entry % 2 == 0:
                        entry //= 2
                        valuation += 1
                    if 2 ** (valuation * row["inverse_epsilon"]) >= r.denominator:
                        indices.append(k)
                self.assertEqual(row[side], {"count": len(indices),
                                             "last_index": indices[-1] if indices else None})

        shifted_matches = {}
        for entry in result["shifted_numerator_tests"]:
            shift = entry["shift"]
            for threshold in entry["thresholds"]:
                t = threshold["inverse_epsilon"]
                matches = []
                for k, r in enumerate(convergents):
                    shifted = r + shift
                    if shifted.denominator <= 1 or shifted.numerator == 0:
                        continue
                    magnitude = abs(shifted.numerator)
                    two_part = 1
                    while magnitude % 2 == 0:
                        magnitude //= 2
                        two_part *= 2
                    if two_part**t >= shifted.denominator:
                        matches.append(k)
                shifted_matches.setdefault(t, set()).update(matches)
                self.assertEqual((threshold["count"], threshold["last_index"]),
                                 (len(matches), matches[-1] if matches else None))
        for row in result["shifted_only_tests"]:
            t = row["inverse_epsilon"]
            new = []
            for k in sorted(shifted_matches[t]):
                r = convergents[k]
                product = abs(r.numerator) * r.denominator
                if (product & -product)**t < r.denominator:
                    new.append(k)
            self.assertEqual((row["count"], row["last_index"]),
                             (len(new), new[-1] if new else None))
        self.assertEqual(convergents[3], Fraction(5, 7))
        self.assertEqual((convergents[3] + 1).numerator, 12)

    def test_independent_cylinder_and_wrong_digit(self):
        # The first five odd primes encode 10110. The interval (22/32, 23/32)
        # lies in the cylinder (2/3, 3/4) of [0; 1, 2].
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "quotients.txt"
            file.write_text("0 1 2\n")
            command = [sys.executable, "-I", "-B", str(CHECKER), "5", str(file)]
            result = json.loads(subprocess.check_output(command, text=True))
            self.assertEqual((result["last_prime"], result["certified_quotients"]), (13, 3))
            self.assertEqual(result["next_complete_quotient_floors_at_endpoints"], [5, 1])
            file.write_text("0 1 3\n")
            wrong = subprocess.run(command, text=True, capture_output=True)
            self.assertNotEqual(wrong.returncode, 0)
            self.assertIn("fails to enclose", wrong.stderr)
