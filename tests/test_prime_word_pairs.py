"""CLI checks against trial division and direct ordered-pair enumeration.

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

SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "prime_word_pairs.py"


def run(*args):
    return subprocess.run([sys.executable, "-I", str(SCRIPT), *map(str, args)],
                          capture_output=True, text=True)


def oracle(n, k, threshold):
    primes = []
    for p in itertools.count(3, 2):
        if all(p % q for q in range(3, math.isqrt(p) + 1, 2)):
            primes.append(p)
            if len(primes) >= n + k - 1:
                break
    words = [tuple(p % 4 for p in primes[i:i+k]) for i in range(n)]
    kept = [i for i in range(n) if threshold is None or words.count(words[i]) <= threshold]
    lags = [b - a for a in kept for b in kept if words[a] == words[b]]
    return dict(last_start_prime=primes[n-1], length=k, starts=n, threshold=threshold,
                retained_starts=len(kept), discarded_types=len(set(words) - {words[i] for i in kept}),
                retained_pairs=len(lags), disjoint_pairs=sum(abs(h) >= k for h in lags),
                intersecting_pairs=sum(abs(h) < k for h in lags),
                positive_lags={str(h): lags.count(h) for h in range(1, n + 1)})


class PrimeWordPairsTest(unittest.TestCase):
    def test_ordered_counts_and_every_lag(self):
        for n, k, threshold in [(16, 4, 2), (16, 4, None), (37, 2, None),
                                (29, 1, 15), (3, 9, None), (7, 4, 0)]:
            expected = oracle(n, k, threshold)
            last = expected["last_start_prime"]
            for option, value in [("--cutoff", last + 1), ("--primes", n)]:
                with self.subTest(n=n, k=k, threshold=threshold, option=option):
                    args = [option, value, "--length", k]
                    if threshold is not None:
                        args.extend(["--threshold", threshold])
                    for lag in range(1, n + 1):
                        args.extend(["--lag", lag])
                    result = run(*args)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(json.loads(result.stdout), expected)

    def test_bad_arguments(self):
        for args in [("--cutoff", 3), ("--primes", -1), ("--primes", 8, "--lag", 0),
                     ("--primes", 5, "--threshold", -1)]:
            self.assertEqual(run("--length", 2, *args).returncode, 2)

    def test_short_strips_and_majority_pairs(self):
        for n, k, t, separated, exact, first, last in [
                (32, 5, 2, 12, 0, 2, 2), (256, 8, 3, 31722, 198, 354, 1330)]:
            result = run("--primes", n, "--length", k, "--strips",
                         "--majority", 0, "--majority", 1, "--majority", t)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout)["strips"], dict(
                width=k**3, short_retained=n, disjoint=separated, exact=exact,
                majority={"0": exact, "1": first, str(t): last}))
        result = run("--cutoff", 138, "--length", 5, "--threshold", 0, "--strips")
        self.assertEqual(json.loads(result.stdout)["strips"]["disjoint"], 0)
        self.assertEqual(run("--primes", 32, "--length", 5, "--majority", 3).returncode, 2)
