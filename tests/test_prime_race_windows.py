"""Direct integer translates and boundaries of finite short-prime races.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

import json
import math
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "prime_race_windows.py"


def run(x, h):
    output = subprocess.check_output([sys.executable, "-I", str(SCRIPT), "--cutoff", str(x),
                                      "--width", str(h), "--width", str(h+1), "--order", "4"])
    return json.loads(output)


class PrimeRaceWindowsTest(unittest.TestCase):
    def test_translates(self):
        for x, h in [(4, 1), (8, 4), (13, 10), (32, 47), (103, 11)]:
            a, b = run(x, h)
            primes = [p for p in range(3, x, 2) if all(p % q for q in range(2, math.isqrt(p)+1))]
            values = {p: (-1 if p % 4 == 3 else 1) for p in primes}
            energy = sum(sum(v for p, v in values.items() if i-h < p <= i)**2
                         for i in range(x+h))
            self.assertEqual(a["energy"], energy)
            self.assertEqual(b["energy"] - energy, len(primes) + 2*a["rectangular"])
            self.assertEqual(energy, a["diagonal"] + 2*a["triangular"][0])

    def test_prime_13_excluded(self):
        a, b = run(13, 10)
        self.assertEqual(a["primes"], 4)
        self.assertEqual(a["energy"], 28)
        self.assertEqual(a["triangular"], [-6, 6, 2, 0, 0])
        self.assertEqual(a["consecutive"], -10)
        self.assertEqual(b["energy"], 32)
