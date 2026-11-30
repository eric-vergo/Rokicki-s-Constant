"""Command-line tests for scripts/least_nonresidue.py.

The script is run as a user runs it (a subprocess per invocation). Its counts are checked
against an independent oracle: primes by trial division (no sieve), least nonresidues by
enumerating the squares modulo p (small p) or by the Jacobi symbol computed with
reciprocity (larger p), never by Euler's criterion. The benchmarks below one million are
the per-class counts of research/verified-program.md.

Run with:  python3 -m unittest discover -s tests -v     (or: python3 -m pytest tests)

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
"""

import json
import math
import subprocess
import sys
import unittest
from collections import Counter
from pathlib import Path

LNR = Path(__file__).resolve().parent.parent / "scripts" / "least_nonresidue.py"


def run(*args, check=True):
    proc = subprocess.run([sys.executable, "-I", "-B", str(LNR), *map(str, args)],
                          capture_output=True, text=True, timeout=600)
    if check and proc.returncode != 0:
        raise AssertionError(f"least_nonresidue.py {args} failed:\n{proc.stderr}")
    return proc


def run_json(*args):
    return json.loads(run(*args, "--json").stdout)


def range_args(ranges):
    return [a for lo, hi in ranges for a in ("--range", f"{lo}:{hi}")]


def is_prime(n):
    """Trial division (deliberately not a sieve)."""
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def odd_primes(k):
    """r_1, ..., r_k by trial division."""
    out, n = [], 3
    while len(out) < k:
        if is_prime(n):
            out.append(n)
        n += 2
    return out


def least_nonresidue_by_squares(p):
    """The least positive integer outside the set of nonzero squares modulo p."""
    squares = {x * x % p for x in range(1, p)}
    return next(k for k in range(1, p) if k not in squares)


def jacobi(a, n):
    """The Jacobi symbol (a/n) for odd n > 0, by quadratic reciprocity."""
    a %= n
    result = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                result = -result
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def least_nonresidue_by_jacobi(p):
    return next(k for k in range(2, p) if jacobi(k, p) == -1)


def oracle_census(lo, hi, n_tests, ell=least_nonresidue_by_squares):
    """Exact census of [lo, hi) for the rule testing the first n_tests odd primes."""
    tested = odd_primes(n_tests)
    nxt = odd_primes(n_tests + 1)[-1]
    out = Counter()
    hist = Counter()
    for p in range(lo, hi):
        if not is_prime(p):
            continue
        out["primes"] += 1
        if p == 2:
            out["excluded_two"] += 1
            continue
        e = ell(p)
        if e == 2:
            out["ineligible"] += 1
            continue
        out["eligible"] += 1
        hist[str(e)] += 1
        yes = e % 4 == 3
        out["yes" if yes else "no"] += 1
        if e in tested:
            predicted = yes
            out["resolved"] += 1
        else:
            predicted = nxt % 4 == 3
            out["unresolved"] += 1
            out["unresolved_yes" if yes else "unresolved_no"] += 1
        out["disagreements"] += predicted != yes
    return out, hist


COUNT_KEYS = ("primes", "excluded_two", "ineligible", "eligible", "yes", "no", "resolved",
              "unresolved", "unresolved_yes", "unresolved_no", "disagreements")


class TestOracle(unittest.TestCase):

    def assert_block(self, block, want, hist):
        for key in COUNT_KEYS:
            self.assertEqual(block[key], want[key], key)
        want_hist = dict(sorted(hist.items(), key=lambda t: int(t[0])))
        self.assertEqual(block["least_nonresidues"], want_hist)

    def test_small_ranges_against_enumerated_squares(self):
        ranges = [(0, 1), (1, 3), (3, 8), (8, 1000), (1000, 1013), (1013, 4000)]
        for n_tests in (0, 1, 2, 3, 5, 12):
            with self.subTest(N=n_tests):
                js = run_json("--tests", n_tests, "--segment-size", 37, *range_args(ranges))
                self.assertEqual(js["rule"]["tested_primes"], odd_primes(n_tests))
                self.assertEqual(js["rule"]["next_prime"], odd_primes(n_tests + 1)[-1])
                total, total_hist = Counter(), Counter()
                for (lo, hi), block in zip(ranges, js["ranges"]):
                    self.assertEqual((block["lo"], block["hi"]), (lo, hi))
                    want, hist = oracle_census(lo, hi, n_tests)
                    self.assert_block(block, want, hist)
                    total.update(want)
                    total_hist.update(hist)
                self.assert_block(js["total"], total, total_hist)

    def test_larger_moduli_against_jacobi_symbol(self):
        ranges = [(10 ** 6, 10 ** 6 + 6000), (10 ** 7, 10 ** 7 + 3000)]
        for n_tests in (2, 7):
            with self.subTest(N=n_tests):
                js = run_json("--tests", n_tests, *range_args(ranges))
                for (lo, hi), block in zip(ranges, js["ranges"]):
                    want, hist = oracle_census(lo, hi, n_tests, least_nonresidue_by_jacobi)
                    self.assert_block(block, want, hist)

    def test_large_fixed_n(self):
        # With N = 60 tests every l(P) below 20000 is resolved, so the rule makes no mistakes.
        js = run_json("--tests", 60, "--range", "0:20000")
        self.assertEqual(js["rule"]["next_prime"], odd_primes(61)[-1])
        want, hist = oracle_census(0, 20000, 60)
        self.assert_block(js["total"], want, hist)
        self.assertEqual(js["total"]["unresolved"], 0)
        self.assertEqual(js["total"]["disagreements"], 0)

    def test_two_is_excluded_and_never_a_least_nonresidue_of_eligible_primes(self):
        js = run_json("--tests", 1, "--range", "0:3", "--range", "3:100")
        self.assertEqual([b["excluded_two"] for b in js["ranges"]], [1, 0])
        self.assertEqual(js["ranges"][0]["eligible"], 0)
        for block in js["ranges"]:
            self.assertNotIn("2", block["least_nonresidues"])
        # 3, 5, 11, 13, 19, 29, 37, 43, 53, 59, 61, 67, 83 have l = 2.
        self.assertEqual(js["ranges"][1]["ineligible"], 13)


class TestEdgeCases(unittest.TestCase):

    def test_empty_eligible_sets(self):
        # [0, 7): primes 2, 3, 5, none eligible. [2, 3): only 2. [24, 29): no prime at all.
        ranges = [(0, 7), (24, 29), (90, 97)]
        js = run_json("--tests", 2, "--by-class", *range_args(ranges))
        first, second, third = js["ranges"]
        self.assertEqual((first["primes"], first["excluded_two"], first["ineligible"]), (3, 1, 2))
        for block in js["ranges"]:
            self.assertEqual(block["eligible"], 0)
            self.assertEqual(block["disagreements"], 0)
            self.assertEqual(block["least_nonresidues"], {})
            self.assertEqual(block["by_class"], [])
            self.assertEqual(block["class_minimum_disagreements"], 0)
        self.assertEqual(second["primes"], 0)
        self.assertEqual(third["primes"], 0)
        only_two = run_json("--tests", 0, "--range", "2:3")["total"]
        self.assertEqual((only_two["primes"], only_two["excluded_two"], only_two["eligible"]),
                         (1, 1, 0))
        text = run("--tests", 2, "--range", "0:7").stdout
        self.assertIn("least nonresidues: none", text)
        self.assertIn("disagreements of the rule: 0 of 0 eligible primes", text)

    def test_single_eligible_prime(self):
        # 7: the squares are 1, 2, 4, so l(7) = 3.
        js = run_json("--tests", 0, "--range", "7:8")["total"]
        self.assertEqual((js["eligible"], js["yes"], js["no"]), (1, 1, 0))
        self.assertEqual(js["least_nonresidues"], {"3": 1})

    def test_n_zero_always_predicts_yes(self):
        js = run_json("--tests", 0, "--by-class", "--range", "0:50000")
        t = js["total"]
        self.assertEqual(js["rule"]["tested_primes"], [])
        self.assertEqual(js["rule"]["next_prime"], 3)
        self.assertEqual(js["rule"]["class_modulus"], 8)
        self.assertEqual(t["resolved"], 0)
        self.assertEqual(t["unresolved"], t["eligible"])
        self.assertEqual(t["disagreements"], t["no"])
        self.assertEqual([r["class"] for r in t["by_class"]], [1, 7])
        self.assertTrue(all(r["unresolved"] and r["prediction"] == "yes" for r in t["by_class"]))

    def test_disjoint_ranges_add_up(self):
        whole = run_json("--tests", 3, "--by-class", "--range", "0:200000")["total"]
        parts = run_json("--tests", 3, "--by-class", "--segment-size", 1000,
                         "--range", "0:12345", "--range", "12345:54321",
                         "--range", "54321:200000")
        self.assertEqual(parts["total"], whole)
        for key in COUNT_KEYS:
            self.assertEqual(sum(b[key] for b in parts["ranges"]), whole[key])
        # The in-sample minimum is taken after summing the classes, never by adding minima.
        self.assertLessEqual(sum(b["class_minimum_disagreements"] for b in parts["ranges"]),
                             whole["class_minimum_disagreements"])

    def test_gaps_between_ranges_are_not_counted(self):
        js = run_json("--tests", 1, "--range", "0:1000", "--range", "5000:6000")
        want_a, _ = oracle_census(0, 1000, 1)
        want_b, _ = oracle_census(5000, 6000, 1)
        self.assertEqual(js["total"]["primes"], want_a["primes"] + want_b["primes"])

    def test_rejected_inputs(self):
        bad = [("--range", "0:10", "--range", "5:20"),
               ("--range", "10:10"),
               ("--range", "-1:10"),
               ("--range", "0:10^40"),
               ("--tests", -1),
               ("--tests", "x"),
               ("--modulus", 0),
               ("--tests", 2, "--modulus", 60),
               ("--segment-size", 0),
               ("--frobnicate",)]
        for args in bad:
            with self.subTest(args=args):
                proc = run(*args, check=False)
                self.assertEqual(proc.returncode, 2)
                self.assertNotIn("Traceback", proc.stderr)

    def test_sparse_classes_and_large_prefix(self):
        sample = run_json("--tests", 10001, "--by-class", "--range", "17:24")
        modulus = sample["rule"]["class_modulus"]
        q = int(modulus, 0) if isinstance(modulus, str) else modulus
        self.assertEqual(q, 8 * math.prod(sample["rule"]["tested_primes"]))
        self.assertEqual(sample["total"]["occupied_classes"], 2)
        self.assertEqual(sample["total"]["disagreements"], 0)
        large = run_json("--modulus", 10 ** 8, "--range", "17:24")
        self.assertEqual(large["total"]["eligible"], 2)

    def test_exceptional_prime_class_prediction(self):
        # 23 divides 1380 and 5 is its first nonsquare. Modulo 28 the
        # eligible prime 7 is exceptional and no odd prime has been tested.
        for m, p, first, prediction in [(1380, 23, 5, "no"), (28, 7, None, "yes")]:
            sample = run_json("--modulus", m, "--by-class", "--range", f"{p}:{p+1}")["total"]
            row, = sample["by_class"]
            self.assertFalse(row["unit"])
            self.assertEqual(row["first_nonsquare"], first)
            self.assertEqual(row["unresolved"], first is None)
            self.assertEqual(row["prediction"], prediction)
            self.assertEqual(sample["disagreements"], 0)

    def test_text_output(self):
        out = run("--tests", 2, "--by-class", "--range", "0:5000", "--range", "5000:9000").stdout
        self.assertIn("## least nonresidue census: N = 2 tested odd primes", out)
        self.assertIn("Next untested odd prime: 7 (3 mod 4)", out)
        self.assertIn("### Range [0, 5000)", out)
        self.assertIn("### Total over 2 disjoint ranges", out)
        self.assertIn("| class | first nonsquare | prediction | yes | no |", out)
        out = run("--modulus", 385, "--range", "0:5000").stdout
        self.assertIn("4 does not divide M, so the first sign is undetermined", out)


class TestClasses(unittest.TestCase):

    def test_classes_modulo_q_n_against_oracle(self):
        """Each class row matches brute force; reciprocity agrees with the squares."""
        for n_tests in (1, 2, 3):
            tested = odd_primes(n_tests)
            q = 8 * math.prod(tested)
            with self.subTest(N=n_tests):
                t = run_json("--tests", n_tests, "--by-class", "--range", "0:30000")["total"]
                self.assertEqual(t["reciprocity_mismatches"], 0)
                want = {}
                firsts = {}
                for p in range(3, 30000):
                    if not is_prime(p):
                        continue
                    e = least_nonresidue_by_squares(p)
                    if e == 2:
                        continue
                    cell = want.setdefault(p % q, [0, 0])
                    cell[0 if e % 4 == 3 else 1] += 1
                    if math.gcd(p, q) == 1:
                        firsts.setdefault(p % q, set()).add(e if e in tested else None)
                rows = {r["class"]: r for r in t["by_class"]}
                self.assertEqual(set(rows), set(want))
                for c, (y, n) in want.items():
                    self.assertEqual((rows[c]["yes"], rows[c]["no"]), (y, n))
                    if c in firsts:
                        self.assertEqual(firsts[c], {rows[c]["first_nonsquare"]})
                self.assertEqual(t["class_minimum_disagreements"],
                                 sum(min(y, n) for y, n in want.values()))
                units = [c for c in range(q) if c % 8 in (1, 7) and math.gcd(c, q) == 1]
                unresolved = [c for c in units if rows.get(c, {}).get("unresolved")]
                self.assertEqual(len(unresolved), len(units) >> n_tests)

    def test_benchmarks_below_one_million(self):
        """N = 2, strict cutoff X = 10^6: research/verified-program.md."""
        js = run_json("--tests", 2, "--by-class", "--range", "0:10^6")
        t = js["total"]
        self.assertEqual(js["rule"]["class_modulus"], 120)
        self.assertEqual((t["eligible"], t["yes"]), (39221, 27493))
        self.assertEqual((t["unresolved"], t["unresolved_yes"], t["unresolved_no"]),
                         (9749, 7849, 1900))
        self.assertEqual(t["disagreements"], 1900)
        self.assertEqual(t["class_minimum_disagreements"], 1900)
        self.assertEqual(t["reciprocity_mismatches"], 0)
        rows = {r["class"]: r for r in t["by_class"]}
        self.assertEqual(len(rows), 16)
        self.assertEqual(sorted(c for c, r in rows.items() if r["unresolved"]), [1, 49, 71, 119])
        for c, pair in ((1, (1965, 461)), (49, (1931, 460)), (71, (1977, 500)),
                        (119, (1976, 479))):
            with self.subTest(c=c):
                self.assertEqual((rows[c]["yes"], rows[c]["no"]), pair)
                self.assertEqual(rows[c]["prediction"], "yes")
        for c, r in rows.items():
            if not r["unresolved"]:
                self.assertEqual(min(r["yes"], r["no"]), 0, c)
        # The rule with the next prime's bit agrees with the class rule on every prime.
        self.assertEqual(run_json("--modulus", 120, "--range", "0:10^6")["total"]["disagreements"],
                         1900)

    def test_benchmarks_below_one_hundred_thousand(self):
        rows = {r["class"]: r for r in
                run_json("--tests", 2, "--by-class", "--range", "0:10^5")["total"]["by_class"]}
        for c, pair in ((1, (234, 52)), (49, (236, 56)), (71, (248, 58)), (119, (232, 57))):
            self.assertEqual((rows[c]["yes"], rows[c]["no"]), pair)


class TestModulus(unittest.TestCase):

    def test_initial_primes_dividing_the_modulus(self):
        cases = {1: (0, 3), 2: (0, 3), 3: (0, 3), 4: (0, 3), 6: (0, 3), 12: (1, 5),
                 36: (1, 5), 60: (2, 7), 120: (2, 7), 385: (0, 3), 420: (3, 11),
                 924: (1, 5), 1155: (0, 3), 4620: (4, 13), 20: (0, 3)}
        for m, (k, nxt) in cases.items():
            with self.subTest(m=m):
                r = run_json("--modulus", m, "--range", "0:10")["rule"]
                self.assertEqual((r["initial_primes_dividing_modulus"], r["next_prime"]), (k, nxt))

    def test_rule_from_the_residue_against_oracle(self):
        """The rule reads signs from P mod M; compare with l(P) by enumerated squares."""
        for m in (1, 12, 60, 84, 385, 420, 924):
            with self.subTest(m=m):
                js = run_json("--modulus", m, "--by-class", "--range", "0:20000")
                t = js["total"]
                k = js["rule"]["initial_primes_dividing_modulus"]
                want, _ = oracle_census(0, 20000, k)
                self.assertEqual(t["disagreements"], want["disagreements"])
                self.assertEqual(t["reciprocity_mismatches"], 0)
                self.assertLessEqual(t["class_minimum_disagreements"], t["disagreements"])
                self.assertEqual(t["exceptional"],
                                 sum(1 for p in range(3, 20000) if m % p == 0 and is_prime(p)
                                     and least_nonresidue_by_squares(p) > 2))
                if m % 4:
                    self.assertEqual(t["disagreements"], t["no"])

    def test_sixty_reveals_the_two_signs_of_one_hundred_twenty(self):
        sixty = run_json("--modulus", 60, "--by-class", "--range", "0:10^6")["total"]
        self.assertEqual(sixty["disagreements"], 1900)
        self.assertEqual(sixty["class_minimum_disagreements"], 1900)
        # "No" exactly on 13, 23, 37, 47 (3 a square, 5 not), and every "no" is correct.
        negative = [r for r in sixty["by_class"] if r["prediction"] == "no"]
        self.assertEqual([r["class"] for r in negative], [13, 23, 37, 47])
        self.assertEqual(sum(r["yes"] for r in negative), 0)
        self.assertEqual(sum(r["no"] for r in negative), 9828)
        positive = [r for r in sixty["by_class"] if r["prediction"] == "yes"]
        self.assertEqual((sum(r["yes"] for r in positive), sum(r["no"] for r in positive)),
                         (27493, 1900))
        twelve = run_json("--modulus", 12, "--range", "0:10^6")["total"]
        n1 = run_json("--tests", 1, "--range", "0:10^6")["total"]
        self.assertEqual(twelve["disagreements"], n1["disagreements"])
        self.assertEqual(run_json("--modulus", 924, "--range", "0:10^6")["total"]["disagreements"],
                         n1["disagreements"])


class TenthPowerCensus(unittest.TestCase):
    def test_ramified_five_and_conditional_denominator(self):
        script = LNR.parents[1] / "research" / "check-quartic-nonresidues.py"
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(script), "--tenth", "--oracle-limit", "2000"],
            capture_output=True, text=True, check=True,
        )
        self.assertIn("Tenth-power-eligible P < 1000000: 1948, quadratic class 3: 1776", result.stdout)
        self.assertIn("quadratic class 3 given distinct failures: 756/928", result.stdout)
        self.assertIn("limiting quadratic class 3: [1889115/2097152, 7556461/8388608]", result.stdout)
        self.assertIn("350819214406015926027599/440000000000000000000000", result.stdout)


if __name__ == "__main__":
    unittest.main()
