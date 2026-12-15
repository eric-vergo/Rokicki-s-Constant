"""Audit signed-shift results against direct enumeration of all reduced fractions."""
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)

import json
import math
from pathlib import Path
import subprocess
import sys
import unittest
from fractions import Fraction

CLI = Path(__file__).resolve().parents[1] / "research/check-shift-convergents.py"


def trial_prefix(bits):
    p, value = 3, 0
    for _ in range(bits):
        while any(p % d == 0 for d in range(2, math.isqrt(p) + 1)):
            p += 2
        value = 2*value + int(p % 4 == 3)
        p += 2
    return value


def direct(cap, eta):
    """No CF assumptions. Compare on the original interval with exact integer powers."""
    prefix = trial_prefix(160)
    unit = 1 << 160
    expected = set()
    for D in range(1, cap + 1):
        odd_part = D // (D & -D)
        for a in range(1, D + 1):
            if math.gcd(D, a) != 1:
                continue
            lo = (D*prefix - a*unit) * odd_part
            hi = lo + D*odd_part
            denom = (a & -a) * unit
            if max(lo, -hi) >= denom:
                continue
            cutoff = denom**eta.denominator
            weight = D**eta.numerator
            if max(-lo, hi)**eta.denominator * weight <= cutoff:
                expected.add((a, D))
            elif max(0, lo, -hi)**eta.denominator * weight < cutoff:
                raise AssertionError((a, D, "trial interval insufficient"))
    return expected


class ShiftConvergents(unittest.TestCase):
    def execute(self, *opts, status=0):
        result = subprocess.run([sys.executable, "-I", "-B", str(CLI), *opts],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, status, result.stderr)
        return json.loads(result.stdout)

    def test_full_search(self):
        for eta in ["1/4", "1/100", "1", "2/3", "2"]:
            with self.subTest(eta=eta):
                result = self.execute("--height", "256", "--eta", eta)
                self.assertTrue(result["complete"])
                self.assertEqual(result["shift_range"], [-8, 8])
                rows = result["hits"]
                expected = direct(256, Fraction(eta))
                self.assertEqual(len(rows), len(expected))
                self.assertEqual({(h["a"], h["D"]) for h in rows}, expected)
                for h in rows:
                    self.assertEqual(h["u"] << max(-h["shift"], 0), h["a"])
                    self.assertEqual(h["q"] << max(h["shift"], 0), h["D"])
                    self.assertEqual(h["u"] % 2, 1)
                    self.assertEqual(h["q"] % 2, 1)

    def test_directions_and_cutoff(self):
        result = self.execute("--height", "32", "--eta", "1/4")
        rows = {(h["a"], h["D"]): h for h in result["hits"]}
        self.assertEqual(rows[1, 1]["shift"], 0)
        self.assertEqual(rows[16, 23]["shift"], -4)
        self.assertEqual(rows[11, 16]["shift"], 4)
        self.assertFalse(rows[11, 16]["legendre_forced"])
        self.assertTrue(rows[12, 17]["legendre_forced"])
        # 22 < 32ρ < 22.5, so 23/1 cannot be an ordinary convergent.
        result = self.execute("--height", "32", "--eta", "1/100")
        row = next(h for h in result["hits"] if h["a"] == 23 and h["D"] == 32)
        self.assertFalse(row["ordinary"])
        self.assertEqual(row["shift"], 5)

    def test_failure_is_visible(self):
        result = self.execute("--bits", "2", "--height", "64", status=1)
        self.assertFalse(result["complete"])
        self.assertTrue(result["uncovered"])
        result = self.execute("--bits", "5", "--height", "32", "--eta", "1/4", status=1)
        self.assertIn((4, 5), [(h["a"], h["D"]) for h in result["undecided"]])

    def test_height_64(self):
        # An independent longer interval, with no CF inversion for the
        # ordinary flag. A convergent lies between its two Farey parents.
        # The mediants with those parents bound its two CF cylinders.
        p, scale = trial_prefix(300), 1 << 300
        for eta, count, missed in [("1/4", 25, 0), ("1/100", 930, 108)]:
            result = self.execute("--height", str(2**64), "--eta", eta)
            self.assertTrue(result["complete"])
            self.assertEqual(result["shift_range"], [-64, 64])
            self.assertEqual((result["bands"], result["tested"]), (2573, 1683))
            rows = result["hits"]
            self.assertEqual(len(rows), count)
            self.assertEqual(sum(not r["ordinary"] for r in rows), missed)
            for row in rows:
                t, u, q = row["shift"], row["u"], row["q"]
                left = Fraction(p << max(t, 0), scale << max(-t, 0))
                right = Fraction((p+1) << max(t, 0), scale << max(-t, 0))
                r = pow(u, -1, q) if q > 1 else 1
                v = (u*r - 1) // q
                low, high = Fraction(u+v, q+r), Fraction(2*u-v, 2*q-r)
                if row["ordinary"]:
                    self.assertTrue(low <= left < right <= high)
                else:
                    self.assertTrue(right <= low or high <= left)
                error = q*q*max(abs(x-Fraction(u, q)) for x in (left, right))
                self.assertLessEqual(error**Fraction(eta).denominator * row["D"], 1)
            if eta == "1/4":
                self.assertEqual((rows[-1]["a"], rows[-1]["D"]), (67750501, 96731136))
            else:
                self.assertIn((4096, 5849, -12),
                              [(r["a"], r["D"], r["shift"]) for r in rows if not r["ordinary"]])

    def test_open_endpoint(self):
        # 1/2 < ρ < 1 follows from one digit. The upper integer is excluded.
        result = self.execute("--bits", "1", "--height", "1")
        self.assertEqual(result["hit_count"], 1)
        self.assertTrue(result["hits"][0]["ordinary"])


if __name__ == "__main__":
    unittest.main()
