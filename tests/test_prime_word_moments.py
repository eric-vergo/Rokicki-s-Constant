"""Test the moment CLI by direct enumeration, independently of its recurrence.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

import itertools
import json
import math
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "prime_word_moments.py"


def run(cutoff, width, word):
    return subprocess.run([sys.executable, "-I", str(SCRIPT), "--cutoff", str(cutoff),
                           "--width", str(width), "--word", word], capture_output=True, text=True)


def direct(cutoff, width, word):
    primes = [n for n in range(3, cutoff + width, 2)
              if all(n % k for k in range(2, math.isqrt(n) + 1))]
    marked, unmarked = [0], [0]
    for p in primes:
        if p >= cutoff:
            break
        choices = [q for q in primes if p < q <= p + width]
        for selected in itertools.combinations(choices, len(word) - 1):
            d = choices.index(selected[-1]) + 2 - len(word)
            while len(marked) <= d:
                marked.append(0)
                unmarked.append(0)
            unmarked[d] += 1
            marked[d] += word == "".join("1" if n % 4 == 3 else "0" for n in (p, *selected))
    return marked, unmarked


class PrimeWordMomentsTest(unittest.TestCase):
    def test_endpoint_and_inversion(self):
        result = json.loads(run(13, 10, "101").stdout)
        self.assertEqual(result, dict(starts=4, width=10, cutoff=13, word="101",
                                     marked=[1, 3, 0], unmarked=[4, 8, 3], excess=[4, 16, -3],
                                     binomial=[17, 10, -3], recovered=4, denominator=32))

    def test_direct_enumeration(self):
        for width, word in [(0, "11"), (3, "01"), (8, "011"), (18, "0011"), (41, "01011")]:
            result = run(61, width, word)
            self.assertEqual(result.returncode, 0, result.stderr)
            got = json.loads(result.stdout)
            self.assertEqual((got["marked"], got["unmarked"]), direct(61, width, word))

    def test_reject_invalid(self):
        for args in [(3, 1, "11"), (19, -1, "11"), (19, 2, "1"), (19, 2, "12")]:
            self.assertEqual(run(*args).returncode, 2)
