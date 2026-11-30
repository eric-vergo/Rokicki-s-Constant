"""Check the prime stammering census against trial division and direct comparisons."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import json
import sys
import tempfile
import unittest
from math import isqrt
from pathlib import Path
from subprocess import run

SCRIPT = Path(__file__).resolve().parents[1] / "scripts/transcendence_evidence.py"


def trial_odd_primes(length):
    primes = []
    for candidate in range(3, sys.maxsize, 2):
        if all(candidate % divisor for divisor in range(2, isqrt(candidate) + 1)):
            primes.append(candidate)
            if len(primes) == length:
                return primes
    raise AssertionError("prime generator exhausted")


def brute_period(bits, period, preperiod_factor, overlap_denominator):
    starts = range(min(preperiod_factor * period, len(bits) - period - 1) + 1)
    counts = dict(tested=len(starts), qualifying=0, qualifying_censored=0,
                  qualifying_at_zero=0, censored_below=0, confirmed_below=0)
    matches = {}
    for start in starts:
        left = bits[start:]
        right = bits[start + period:]
        overlap = next((j for j, (a, b) in enumerate(zip(left, right)) if a != b), len(right))
        censored = overlap == len(right)
        if overlap * overlap_denominator >= period:
            counts["qualifying"] += 1
            counts["qualifying_censored"] += censored
            counts["qualifying_at_zero"] += start == 0
            matches[start] = (overlap, censored)
        elif censored:
            counts["censored_below"] += 1
        else:
            counts["confirmed_below"] += 1
    return counts, matches


class PrimeStammeringTest(unittest.TestCase):
    def test_census_through_cli(self):
        cases = [(2, 1, 2, 1), (5, 4, 0, 2), (11, 10, 3, 1), (67, 40, 2, 3)]
        corner_counts = dict.fromkeys(("qualifying_at_zero", "qualifying_censored",
                                      "censored_below", "confirmed_below"), 0)
        for length, max_period, factor, denominator in cases:
            with self.subTest(N=length, P=max_period, C=factor, D=denominator):
                primes = trial_odd_primes(length)
                bits = [int(prime % 4 == 3) for prime in primes]
                with tempfile.TemporaryDirectory() as cache:
                    command = [sys.executable, "-B", str(SCRIPT), "stammer",
                               "--N", str(length), "--max-period", str(max_period),
                               "--preperiod-factor", str(factor),
                               "--overlap-denominator", str(denominator), "--cache", cache, "--balance-screen"]
                    result = run(command, capture_output=True, text=True, check=True)
                    census = json.loads(result.stdout)
                metadata = dict(digits=length, max_period=max_period, preperiod_factor=factor,
                                overlap_denominator=denominator, first_prime=primes[0],
                                last_prime=primes[-1])
                self.assertEqual({key: census[key] for key in metadata}, metadata)
                records = census["periods"]
                self.assertEqual([record["period"] for record in records],
                                 list(range(1, max_period + 1)))
                balance = dict(fully_observed=0, equal_overlap_counts=0,
                               exact_matches=0, exact_balanced_period=0)
                totals = {}
                for record in records:
                    period = record["period"]
                    counts, expected_matches = brute_period(bits, period, factor, denominator)
                    h = (period + denominator - 1) // denominator
                    for u in range(min(factor * period, length - period - h) + 1):
                        left, right = bits[u:u+h], bits[u+period:u+period+h]
                        balance["fully_observed"] += 1
                        balance["equal_overlap_counts"] += sum(left) == sum(right)
                        balance["exact_matches"] += left == right
                        balance["exact_balanced_period"] += (
                            left == right and 2 * sum(bits[u:u+period]) == period)
                    actual_counts = {key: record[key] for key in counts}
                    self.assertEqual(actual_counts, counts, f"period {period}")
                    for key, count in counts.items():
                        totals[key] = totals.get(key, 0) + count
                    for key in corner_counts:
                        corner_counts[key] += counts[key]
                    matches = {}
                    last_range = None
                    for segment in record["matches"]:
                        first = segment["first_start"]
                        last = segment["last_start"]
                        end = segment["match_end"]
                        censored = segment["censored"]
                        self.assertLessEqual(first, last)
                        self.assertIsInstance(censored, bool)
                        if last_range is not None:
                            self.assertLess(last_range["last_start"], first)
                            if last_range["last_start"] + 1 == first:
                                prior_end = last_range["match_end"], last_range["censored"]
                                self.assertNotEqual(prior_end, (end, censored))
                        for start in range(first, last + 1):
                            matches[start] = (end - start, censored)
                        last_range = segment
                    self.assertEqual(matches, expected_matches, f"period {period}")
                self.assertEqual(census["balance_screen"], balance)
                self.assertEqual({key: census["totals"][key] for key in totals}, totals)
        for key, count in corner_counts.items():
            self.assertGreater(count, 0, key)

    def test_period_requires_two_observable_starts(self):
        for length, period in [(1, 1), (5, 5), (5, 6)]:
            with self.subTest(N=length, P=period), tempfile.TemporaryDirectory() as cache:
                result = run([sys.executable, "-B", str(SCRIPT), "stammer",
                              "--N", str(length), "--max-period", str(period), "--cache", cache, "--balance-screen"],
                             capture_output=True, text=True)
                self.assertEqual(result.returncode, 2)
                self.assertIn("stammer requires 1 ≤ max-period < N", result.stderr)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
