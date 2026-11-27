"""Command-line regression tests for scripts/rho.py and scripts/consecutive_primes.py.

The scripts are run as a user runs them (a subprocess per invocation) and their output is
checked against an independent prime oracle (trial division, no sieve), against exact
rational arithmetic done here, and against known values below 10^6.

Run with:  python3 -m unittest discover -s tests -v     (or: python3 -m pytest tests)

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
"""

import itertools
import json
import math
import subprocess
import sys
import unittest
from collections import Counter
from fractions import Fraction
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent.parent / "scripts"
RHO = SCRIPTS / "rho.py"
CP = SCRIPTS / "consecutive_primes.py"

# rho to 17 decimals, from the repository's research notes (independent computation).
RHO_DECIMALS = "0.70040013796579773"


def run(script, *args, check=True):
    proc = subprocess.run([sys.executable, "-I", str(script), *map(str, args)],
                          capture_output=True, text=True, timeout=600)
    if check and proc.returncode != 0:
        raise AssertionError(f"{script.name} {args} failed:\n{proc.stderr}")
    return proc


def run_json(script, *args):
    return json.loads(run(script, *args, "--json").stdout)


def oracle_primes(n):
    """Primes < n by trial division (deliberately not a sieve)."""
    ps = []
    for k in range(2, n):
        if all(k % p for p in itertools.takewhile(lambda p: p * p <= k, ps)):
            ps.append(k)
    return ps


ORACLE = oracle_primes(40000)


def labelled(q, table):
    """(p, label) for oracle primes coprime to q."""
    return [(p, table[p % q]) for p in ORACLE if p % q in table]


MOD4 = {1: "1", 3: "3"}
MOD5_QUADRATIC = {1: "+1", 4: "+1", 2: "-1", 3: "-1"}


class TestRho(unittest.TestCase):

    def test_text_output_matches_oeis_and_known_value(self):
        out = run(RHO).stdout
        bits = "".join("1" if p % 4 == 3 else "0" for p in ORACLE[1:12])
        expected = [int(bits[:k - 1], 2) for k in range(2, 13)]
        self.assertIn(f"a(2..12) = {expected}", out)
        lines = {ln.split()[1]: ln.split()[-1] for ln in out.splitlines()
                 if ln.strip().startswith("rho")}
        self.assertTrue(lines[">="].startswith(RHO_DECIMALS[:-1]))
        self.assertTrue(lines["<"].startswith(RHO_DECIMALS[:-1]))
        self.assertIn("certified prefix", out)
        self.assertIn("binary expansion: 0." +
                      "".join("1" if p % 4 == 3 else "0" for p in ORACLE[1:60]) + "...", out)

    def check_certificate(self, n, digits):
        js = run_json(RHO, n, digits)
        k = n - 1
        num = int("".join("1" if p % 4 == 3 else "0" for p in ORACLE[1:n]), 2)
        self.assertEqual(int(js["numerator"]), num)
        self.assertEqual(js["denominator_log2"], k)
        self.assertEqual(js["last_prime"], ORACLE[n - 1])
        lo, hi = Fraction(num, 2 ** k), Fraction(num + 1, 2 ** k)
        # outward rounding
        self.assertLessEqual(Fraction(js["lower"]), lo)
        self.assertGreaterEqual(Fraction(js["upper"]), hi)
        self.assertEqual(len(js["lower"].split(".")[1]), digits)
        self.assertLess(Fraction(js["upper"]) - Fraction(js["lower"]),
                        hi - lo + Fraction(2, 10 ** digits))
        # certified truncation: every x in (lo, hi) starts with the prefix
        d = js["truncated_digits"]
        pre = Fraction(js["truncated_prefix"])
        self.assertLessEqual(pre, lo)
        self.assertLessEqual(hi, pre + Fraction(1, 10 ** d))
        # and one more digit is impossible: a grid point lies strictly inside
        b = Fraction(js["prefix_boundary"])
        self.assertEqual(js["prefix_boundary_digits"], d + 1)
        self.assertTrue(lo < b < hi)
        # certified rounding: the interval lies within half a unit of the rounded value
        r = js["rounded_digits"]
        half = Fraction(1, 2 * 10 ** r)
        v = Fraction(js["rounded_value"])
        self.assertLessEqual(v - half, lo)
        self.assertLessEqual(hi, v + half)
        return js

    def test_certificates_against_exact_arithmetic(self):
        for n, digits in ((2, 3), (10, 5), (60, 20), (400, 60)):
            with self.subTest(n=n):
                self.check_certificate(n, digits)

    def test_certified_prefix_agrees_with_known_decimals(self):
        js = self.check_certificate(400, 60)
        self.assertGreaterEqual(js["truncated_digits"], 100)
        pre = js["truncated_prefix"]
        self.assertEqual(pre[:len(RHO_DECIMALS)], RHO_DECIMALS)

    def test_rounding_beyond_truncation(self):
        # An interval straddling 7/10 certifies no truncated decimal but rounds to 0.700.
        sys.path.insert(0, str(SCRIPTS))
        try:
            import rho
        finally:
            sys.path.pop(0)
        cert = rho.certify(Fraction(6999, 10000), Fraction(7001, 10000))
        self.assertEqual(cert["truncated_digits"], 0)
        self.assertEqual(cert["prefix_boundary"], "0.7")
        self.assertEqual(cert["rounded_digits"], 3)
        self.assertEqual(cert["rounded_value"], "0.700")

    def test_bad_arguments(self):
        for args in (("1",), ("x",), ("10", "-1")):
            with self.subTest(args=args):
                proc = run(RHO, *args, check=False)
                self.assertEqual(proc.returncode, 2)
                self.assertNotIn("Traceback", proc.stderr)


class TestSieveAgainstOracle(unittest.TestCase):

    def test_count_small_segments(self):
        ranges = [(0, 1), (1, 3), (3, 4999), (4999, 12345), (12345, 40000)]
        args = [a for lo, hi in ranges for a in ("--range", f"{lo}:{hi}")]
        for q in (4, 5, 12):
            with self.subTest(q=q):
                js = run_json(CP, "count", "--mod", q, "--segment-size", 37, *args)
                for (lo, hi), r in zip(ranges, js["ranges"]):
                    ps = [p for p in ORACLE if lo <= p < hi]
                    self.assertEqual(r["primes"], len(ps))
                    self.assertEqual(r["ramified"], sum(q % p == 0 for p in ps))
                    want = Counter(str(p % q) for p in ps if math.gcd(p, q) == 1)
                    self.assertEqual(r["counts"], {x: want[x] for x in js["labels"]})
                self.assertEqual(js["total"]["primes"], len(ORACLE))

    def oracle_words(self, seq, lo, hi, length):
        out = Counter()
        for i in range(len(seq) - length + 1):
            if lo <= seq[i][0] < hi:
                out[tuple(x for _, x in seq[i:i + length])] += 1
        return out

    def test_transitions_mod4(self):
        seq = labelled(4, MOD4)
        js = run_json(CP, "transitions", "--mod", 4, "--segment-size", 53,
                      "--range", "0:3000", "--range", "3000:20000")
        for (lo, hi), r in zip([(0, 3000), (3000, 20000)], js["ranges"]):
            want = self.oracle_words(seq, lo, hi, 2)
            got = {tuple(w["word"]): w["observed"] for w in r["words"]}
            self.assertEqual(got, {w: want[w] for w in got})
            self.assertEqual(r["tuples"], sum(want.values()))
        whole = run_json(CP, "transitions", "--mod", 4, "--range", "0:20000")
        self.assertEqual([w["observed"] for w in js["total"]["words"]],
                         [w["observed"] for w in whole["ranges"][0]["words"]])

    def test_words_mod5_quadratic(self):
        seq = labelled(5, MOD5_QUADRATIC)
        js = run_json(CP, "words", "--mod", 5, "--classes", "quadratic", "--length", 3,
                      "--segment-size", 41, "--range", "2:777", "--range", "1000:25000")
        for (lo, hi), r in zip([(2, 777), (1000, 25000)], js["ranges"]):
            want = self.oracle_words(seq, lo, hi, 3)
            got = {tuple(w["word"]): w["observed"] for w in r["words"]}
            self.assertEqual(got, {w: want[w] for w in got})
            self.assertEqual(len(got), 8)

    def test_run_start_index_phases(self):
        primes = ORACLE[1:]
        groups = [(label, list(group)) for label, group in itertools.groupby(
            enumerate(primes), key=lambda pair: str(pair[1] % 4))]
        ranges = [(0, 4), (7, 8), (8, 12), (100, 300), (305, 850)]
        args = list(itertools.chain.from_iterable(("--range", f"{lo}:{hi}") for lo, hi in ranges))
        report = run_json(CP, "runs", "--start-index-mod", 3, "--segment-size", 7, *args)
        for block, intervals in [*zip(report["ranges"], ([r] for r in ranges)),
                                 (report["total"], ranges)]:
            records = {}
            for label, group in groups[1:-1]:
                m, p = group[0]
                if not any(lo <= p < hi for lo, hi in intervals):
                    continue
                key = (m % 3, label)
                if key in records and records[key]["length"] >= len(group):
                    continue
                records[key] = dict(phase=m % 3, label=label, length=len(group),
                                    start_index=m, preceding_index=m - 1,
                                    next_change_index=m + len(group), preceding_prime=primes[m - 1],
                                    first_prime=p, last_prime=group[-1][1],
                                    next_prime=primes[m + len(group)])
            self.assertEqual(block["phase_records"], [records[k] for k in sorted(records)])
            self.assertEqual(block["odd_primes_in_range"],
                             sum(any(lo <= p < hi for lo, hi in intervals) for p in primes))

    def test_runs_mod4(self):
        seq = labelled(4, MOD4)
        runs = [(g[0][0], g[-1][0], x, len(g)) for x, grp in
                itertools.groupby(seq, key=lambda t: t[1]) for g in [list(grp)]]
        # only the last oracle run may be truncated; it starts after every range used below
        self.assertGreaterEqual(runs[-1][0], 30011)
        ranges = [(0, 100), (100, 4999), (4999, 30011)]
        js = run_json(CP, "runs", "--mod", 4, "--segment-size", 29,
                      *[a for lo, hi in ranges for a in ("--range", f"{lo}:{hi}")])
        for (lo, hi), r in zip(ranges, js["ranges"]):
            mine = [t for t in runs if lo <= t[0] < hi]
            for x in ("1", "3"):
                hist = Counter(str(t[3]) for t in mine if t[2] == x)
                self.assertEqual(r["histogram"][x], dict(hist))
                best = max((t for t in mine if t[2] == x), key=lambda t: (t[3], -t[0]))
                self.assertEqual(r["longest"][x],
                                 {"length": best[3], "first_prime": best[0],
                                  "last_prime": best[1]})

    def test_errors_are_binary_shifts_of_rho(self):
        """Bin counts of floor(2^k E_N), E_N = 2^N (rho - S_N), from exact rationals."""
        seq = labelled(4, MOD4)  # the odd primes p'_1 = 3, p'_2 = 5, ... with labels
        bits = [int(x == "3") for _, x in seq]
        m = len(bits) - 1
        r_m = Fraction(int("".join(map(str, bits[:m])), 2), 2 ** m)  # r_m < rho < r_m + 2^-m
        k = 3
        ranges = [(0, 10000), (10000, 30000)]
        js = run_json(CP, "errors", "--segment-size", 61, "--bits", k,
                      *[a for lo, hi in ranges for a in ("--range", f"{lo}:{hi}")])
        self.assertEqual((js["bits"], js["denominator"]), (k, 8))
        for (lo, hi), r in zip(ranges, js["ranges"]):
            want = Counter()
            for n, (p, _) in enumerate(seq):  # p is the starting prime p'_{N+1}, N = n
                if not lo <= p < hi:
                    continue
                s_n = Fraction(int("".join(map(str, bits[:n])) or "0", 2), 2 ** n)
                low, high = 2 ** n * (r_m - s_n), 2 ** n * (r_m - s_n + Fraction(1, 2 ** m))
                i = math.floor(2 ** k * low)
                self.assertLessEqual(2 ** k * high, i + 1)  # floor(2^k E_N) = i exactly
                self.assertEqual(i, int("".join(map(str, bits[n:n + k])), 2))
                want[i] += 1
            self.assertEqual(r["bins"], [[i, want[i]] for i in range(2 ** k)])
            self.assertEqual(r["samples"], sum(want.values()))

    def test_errors_share_the_word_count(self):
        args = ("--range", "0:7000", "--range", "7000:20000")
        for whole in ((), ("--whole",)):
            with self.subTest(whole=whole):
                e = run_json(CP, "errors", "--bits", 2, *args, *whole)
                t = run_json(CP, "transitions", *args, *whole)
                obs = {tuple(w["word"]): w["observed"] for w in t["total"]["words"]}
                self.assertEqual(e["total"]["bins"],
                                 [[0, obs[("1", "1")]], [1, obs[("1", "3")]],
                                  [2, obs[("3", "1")]], [3, obs[("3", "3")]]])
                self.assertEqual(e["total"]["samples"], t["total"]["tuples"])

    def test_whole_tuples_mod4(self):
        seq = labelled(4, MOD4)
        ranges = [(0, 3001), (3001, 20000)]
        js = run_json(CP, "words", "--length", 3, "--whole", "--segment-size", 43,
                      *[a for lo, hi in ranges for a in ("--range", f"{lo}:{hi}")])
        for (lo, hi), r in zip(ranges, js["ranges"]):
            want = Counter(tuple(x for _, x in seq[i:i + 3]) for i in range(len(seq) - 2)
                           if lo <= seq[i][0] and seq[i + 2][0] < hi)
            got = {tuple(w["word"]): w["observed"] for w in r["words"]}
            self.assertEqual(got, {w: want[w] for w in got})
            self.assertEqual(r["tuples"], sum(want.values()))


class TestBenchmarksBelowOneMillion(unittest.TestCase):

    def test_prime_counts(self):
        js = run_json(CP, "count", "--mod", 4, "--range", "0:10^5", "--range", "1e5:1_000_000")
        self.assertEqual(js["ranges"][0]["primes"], 9592)
        self.assertEqual(js["total"]["primes"], 78498)
        self.assertEqual(js["total"]["counts"], {"1": 39175, "3": 39322})
        self.assertEqual(js["total"]["ramified"], 1)

    def test_normalised_errors(self):
        # E_0 = rho = 0.70040013...: floor(2^10 rho) = 717, the bits of 3, 5, ..., 31
        js = run_json(CP, "errors", "--range", "0:4", "--bits", 10)
        self.assertEqual([b for b in js["total"]["bins"] if b[1]], [[717, 1]])
        self.assertEqual(717, math.floor(1024 * Fraction(RHO_DECIMALS)))
        # starting primes below 10^6: E_N < 1/2 iff the starting prime is 1 mod 4
        js = run_json(CP, "errors", "--range", "0:10^5", "--range", "10^5:10^6")
        self.assertEqual(js["total"]["bins"], [[0, 39175], [1, 39322]])
        self.assertEqual(js["total"]["samples"], 78497)
        # with the whole word below 10^6 the last odd prime 999983 cannot start a 2-bit word
        js = run_json(CP, "errors", "--range", "0:10^6", "--bits", 2, "--whole")
        self.assertEqual(js["total"]["samples"], 78496)

    def test_transitions_partition_the_primes(self):
        js = run_json(CP, "transitions", "--mod", 4, "--range", "0:10^5",
                      "--range", "10^5:10^6")
        self.assertEqual(js["total"]["tuples"], 78497)  # one pair per odd prime below 10^6
        self.assertEqual(sum(w["observed"] for w in js["total"]["words"]), 78497)
        obs = {tuple(w["word"]): w["observed"] for w in js["total"]["words"]}
        # Lemke Oliver-Soundararajan: consecutive primes avoid repeating their class
        self.assertLess(obs[("1", "1")] + obs[("3", "3")], obs[("1", "3")] + obs[("3", "1")])
        # adjacent pairs with both odd primes below 10^6: one fewer (999983, 1000003)
        js = run_json(CP, "transitions", "--range", "0:10^6", "--whole")
        self.assertEqual(js["total"]["tuples"], 78496)
        self.assertEqual(sum(w["observed"] for w in js["total"]["words"]), 78496)
        whole = {tuple(w["word"]): w["observed"] for w in js["total"]["words"]}
        self.assertEqual((999983 % 4, 1000003 % 4), (3, 3))  # the one dropped pair is (3, 3)
        obs[("3", "3")] -= 1
        self.assertEqual(whole, obs)

    def test_longest_runs_in_first_million_digits(self):
        js = run_json(CP, "runs", "--mod", 4, "--range", "12270000:12270400")
        self.assertEqual(js["ranges"][0]["longest"]["1"],
                         {"length": 16, "first_prime": 12270077, "last_prime": 12270317})
        js = run_json(CP, "runs", "--mod", 4, "--range", "9177400:9177700")
        self.assertEqual(js["ranges"][0]["longest"]["3"],
                         {"length": 15, "first_prime": 9177431, "last_prime": 9177611})


def brute_c1_shares(q, table, word):
    units = sorted(table)
    phi, r = len(units), len(word)
    share = c1 = Fraction(0)
    for a in itertools.product(units, repeat=r):
        if tuple(table[x] for x in a) != tuple(word):
            continue
        eq = sum(a[i] == a[i + 1] for i in range(r - 1))
        share += Fraction(1, phi ** r)
        c1 += Fraction(phi, 2) * (Fraction(r - 1, phi) - eq) / phi ** r
    return share, c1


class TestLemkeOliverSoundararajan(unittest.TestCase):

    def shares(self, *args):
        js = run_json(CP, *args, "--range", "0:2000")
        return js, {tuple(w["word"]): (Fraction(w["uniform_share"]), Fraction(w["c1_share"]))
                    for w in js["total"]["words"]}

    def test_published_c1_values(self):
        _, s = self.shares("transitions", "--mod", 4)
        self.assertEqual(s[("1", "1")], (Fraction(1, 4), Fraction(-1, 8)))
        self.assertEqual(s[("1", "3")], (Fraction(1, 4), Fraction(1, 8)))
        # q = 10: c1 = -3/2 on the diagonal and +1/2 off it, each over phi^2 = 16
        _, s = self.shares("transitions", "--mod", 10)
        self.assertEqual(s[("1", "1")][1], Fraction(-3, 32))
        self.assertEqual(s[("1", "3")][1], Fraction(1, 32))

    def test_mod5_aggregations(self):
        _, s = self.shares("transitions", "--mod", 5, "--classes", "quadratic")
        self.assertEqual(s[("+1", "+1")], (Fraction(1, 4), Fraction(-1, 8)))
        self.assertEqual(s[("+1", "-1")], (Fraction(1, 4), Fraction(1, 8)))
        js, s = self.shares("transitions", "--mod", 5, "--classes", "quartic")
        self.assertEqual(js["classes"], {"1": [1], "i": [2], "-1": [4], "-i": [3]})
        self.assertEqual(s[("i", "i")][1], Fraction(-3, 32))
        self.assertEqual(s[("i", "-i")][1], Fraction(1, 32))
        _, s = self.shares("transitions", "--mod", 5, "--classes", "quartic-residue")
        self.assertEqual(s[("res", "res")][1], Fraction(-3, 32))
        self.assertEqual(s[("non", "non")][1], Fraction(-3, 32))
        self.assertEqual(s[("res", "non")][1], Fraction(3, 32))

    def test_aggregation_matches_brute_force(self):
        cases = [(("--mod", 5, "--classes", "quadratic"), 5, MOD5_QUADRATIC),
                 (("--mod", 5, "--classes", "quartic"), 5,
                  {1: "1", 2: "i", 4: "-1", 3: "-i"}),
                 (("--mod", 7, "--partition", "1,2,4|3,5,6"), 7,
                  {1: "1,2,4", 2: "1,2,4", 4: "1,2,4", 3: "3,5,6", 5: "3,5,6", 6: "3,5,6"})]
        for args, q, table in cases:
            for length in (1, 3, 4):
                with self.subTest(args=args, length=length):
                    _, s = self.shares("words", *args, "--length", length)
                    for word, got in s.items():
                        self.assertEqual(got, brute_c1_shares(q, table, word))
                    self.assertEqual(sum(v[0] for v in s.values()), 1)
                    self.assertEqual(sum(v[1] for v in s.values()), 0)

    def test_prediction_is_labelled_first_order(self):
        js = run_json(CP, "transitions", "--mod", 4, "--range", "0:10^4")
        self.assertIn("c2", js["prediction_note"])
        self.assertIn("omitted", js["prediction_note"])
        r = js["total"]
        for w in r["words"]:
            pred = r["tuples"] * (float(Fraction(w["uniform_share"]))
                                  + float(Fraction(w["c1_share"])) * r["mean_loglog_over_log"])
            self.assertAlmostEqual(w["predicted_first_order"], pred, places=2)
        text = run(CP, "transitions", "--mod", 4, "--range", "0:10^4").stdout
        self.assertIn("| from \\ to | 1 | 3 |", text)
        self.assertIn("LO-S first order", text)
        self.assertIn("c2 term is omitted", text)


class TestCommandLineErrors(unittest.TestCase):

    def test_rejected_inputs(self):
        bad = [("count", "--range", "0:10", "--range", "5:20"),
               ("count", "--range", "10:10"),
               ("count", "--range", "-1:10"),
               ("count", "--range", "0:10^40"),
               ("count", "--mod", 4, "--classes", "quadratic"),
               ("count", "--mod", 7, "--classes", "quartic"),
               ("count", "--mod", 5, "--partition", "1,4|2"),
               ("count", "--mod", 5, "--partition", "1,4|2,3,5"),
               ("errors", "--mod", 5),
               ("errors", "--mod", 4, "--partition", "1|3"),
               ("errors", "--bits", 0),
               ("errors", "--bits", 17),
               ("errors", "--bin", 3),
               ("runs", "--whole"),
               ("words", "--length", 0),
               ("frobnicate",)]
        for args in bad:
            with self.subTest(args=args):
                proc = run(CP, *args, check=False)
                self.assertEqual(proc.returncode, 2)
                self.assertNotIn("Traceback", proc.stderr)

    def test_text_output_of_every_command(self):
        for cmd in ("count", "transitions", "words", "runs", "errors"):
            with self.subTest(cmd=cmd):
                out = run(CP, cmd, "--range", "0:5000", "--range", "5000:9000").stdout
                self.assertIn("### Range [0, 5000)", out)
                self.assertIn("### Total over 2 disjoint ranges", out)


if __name__ == "__main__":
    unittest.main()
