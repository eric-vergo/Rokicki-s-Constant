"""Command-line tests of the Lemke Oliver-Soundararajan constants and predictions in
scripts/consecutive_primes.py (the c2 term, the cumulative model and the integral (2.16)).

Every check runs the script as a user does (one subprocess per invocation) and compares its
JSON output with statements printed in the primary source, Lemke Oliver and Soundararajan,
"Unexpected biases in the distribution of consecutive primes", arXiv:1603.03720 (equation
and page numbers of the arXiv version): closed forms of c2 for q = 3, 4, 5, 8, 12, the
diagonal formula and the symmetric sum (1.2), Conjecture "quad" on the quadratic
character, Conjecture "skip" on p_n and p_{n+2}, and the numerical tables of Section 5.
Independent oracles (trial-division primes, a digamma series, a direct Euler product) are
implemented here, not imported from the script.

The test of the observed counts below 10^9 sieves 5 * 10^7 primes; it runs only when the
environment variable ROKICKI_SLOW_TESTS is set.

Run with:  python3 -m unittest discover -s tests -v

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
"""

import cmath
import itertools
import json
import math
import os
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

CP = Path(__file__).resolve().parent.parent / "scripts" / "consecutive_primes.py"
LOG = math.log
TWO_PI = 2 * math.pi


def run(*args, check=True):
    proc = subprocess.run([sys.executable, "-I", str(CP), *map(str, args)],
                          capture_output=True, text=True, timeout=1800)
    if check and proc.returncode != 0:
        raise AssertionError(f"{args} failed:\n{proc.stderr}")
    return proc


def run_json(*args):
    return json.loads(run(*args, "--json").stdout)


def pair_constants(q):
    js = run_json("predict", "--mod", q, "--at", 1000)
    return {tuple(p["pair"]): p["c2"] for p in js["pairs"]}, js


def oracle_primes(n):
    """Primes < n by trial division (deliberately not a sieve)."""
    ps = []
    for k in range(2, n):
        if all(k % p for p in itertools.takewhile(lambda p: p * p <= k, ps)):
            ps.append(k)
    return ps


def digamma(x):
    """psi(x) for x > 0 by recurrence and the asymptotic series (independent of Gauss's
    digamma theorem used by the script)."""
    acc = 0.0
    while x < 20:
        acc -= 1 / x
        x += 1
    inv2 = 1 / (x * x)
    series = inv2 * (1 / 12 - inv2 * (1 / 120 - inv2 * (1 / 252 - inv2 * (1 / 240
                                                                         - inv2 / 132))))
    return acc + LOG(x) - 1 / (2 * x) - series


# Section 5, table for q = 5 (pp. 15-16): pi(x; 5, (a, b)), in units of 10^6 at x = 10^9
# and of 10^9 at x = 10^12, for the lexicographically first of (a, b) and (-b, -a).
Q5_PAIRS = [(1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]
Q5_ACTUAL = {10 ** 9: [2.328, 3.842, 3.796, 2.745, 3.244, 2.228, 3.444, 3.047, 3.595, 4.092],
             10 ** 12: [1.848, 2.704, 2.706, 2.145, 2.386, 1.811, 2.499, 2.301, 2.586, 2.867]}
Q5_REFINED = {10 ** 9: [2.354, 3.774, 3.835, 2.750, 3.149, 2.337, 3.391, 3.033, 3.568, 4.176],
              10 ** 12: [1.863, 2.682, 2.717, 2.141, 2.352, 1.856, 2.477, 2.295, 2.570,
                         2.893]}
Q5_UNIT = {10 ** 9: 10 ** 3, 10 ** 12: 10 ** 6}  # one unit of the last printed digit
# Section 5, tables for q = 3, 4 (pp. 14-15) and q = 8 (p. 15): rows (2.16).
Q34_REFINED = {3: {10 ** 9: (1.137e7, 1.405e7), 10 ** 10: (1.028e8, 1.247e8),
                   10 ** 11: (9.383e8, 1.121e9), 10 ** 12: (8.630e9, 1.017e10)},
               4: {10 ** 9: (1.148e7, 1.395e7), 10 ** 10: (1.037e8, 1.239e8),
                   10 ** 11: (9.450e8, 1.114e9), 10 ** 12: (8.684e9, 1.012e10)}}
Q8_REFINED = {10 ** 9: (2.369e6, 3.462e6, 3.370e6, 3.511e6),
              10 ** 11: (2.016e8, 2.775e8, 2.709e8, 2.795e8),
              10 ** 12: (1.876e9, 2.523e9, 2.466e9, 2.537e9)}

# All 16 ordered pairs of consecutive primes p_n < 10^9, p_n coprime to 5 (2 included, the
# pair (3, 7) skipping 5), rows a = 1..4, columns b = 1..4.
BILLION = [[2328414, 3842263, 3795751, 2744958], [3243702, 2227957, 3443708, 3796948],
           [3046813, 3595469, 2229686, 3840531], [4092457, 3046626, 3243354, 2328896]]


class TestSecondOrderConstants(unittest.TestCase):

    def test_moduli_three_and_four(self):
        # (5.1): pi(x; q, a) = li(x)/4 (1 -+ log(2 pi log x / q) / (2 log x)), q = 3, 4
        for q in (3, 4):
            c2, js = pair_constants(q)
            for (a, b), v in c2.items():
                with self.subTest(q=q, pair=(a, b)):
                    self.assertAlmostEqual(v, (-1 if a == b else 1) * LOG(TWO_PI / q) / 2,
                                           places=12)
                    self.assertEqual(Fraction(next(p["c1"] for p in js["pairs"]
                                                   if tuple(p["pair"]) == (a, b))),
                                     Fraction(-1 if a == b else 1, 2))

    def test_modulus_eight(self):
        c2, _ = pair_constants(8)
        want = {0: (5 * LOG(2) - 3 * LOG(math.pi)) / 2, 2: (LOG(math.pi) - LOG(2)) / 2,
                6: (LOG(math.pi) - LOG(2)) / 2, 4: (LOG(math.pi) - 3 * LOG(2)) / 2}
        for (a, b), v in c2.items():
            with self.subTest(pair=(a, b)):
                self.assertAlmostEqual(v, want[(b - a) % 8], places=12)

    def test_modulus_twelve(self):
        c2, _ = pair_constants(12)
        a12 = (c2[1, 5] - c2[5, 1]) / (TWO_PI / math.sqrt(3))
        self.assertAlmostEqual(a12, 1.036, places=3)  # "A_{12,chi} ~ 1.036" (p. 16)
        k = math.pi / math.sqrt(3) * a12
        table = {(1, 5): LOG(TWO_PI / 9) / 2 + k, (1, 7): LOG(math.pi / 8) / 2,
                 (1, 11): LOG(TWO_PI) / 2 - k, (5, 1): LOG(TWO_PI / 9) / 2 - k,
                 (5, 7): LOG(TWO_PI) / 2 + k, (7, 1): LOG(math.pi / 8) / 2,
                 (7, 5): LOG(TWO_PI) / 2 - k, (11, 1): LOG(TWO_PI) / 2 + k}
        for pair, v in table.items():
            with self.subTest(pair=pair):
                self.assertAlmostEqual(c2[pair], v, places=12)

    def test_modulus_five_closed_form(self):
        """c2(5; (a, b)) = log(2 pi/5)/2 + (5/2) Re(L(0,chi) L(1,chi) A_{5,chi}
        [conj chi(b-a) + (conj chi(b) - conj chi(a))/4]) for a != b, with either complex
        character, against an independent L(1, chi) and Euler product."""
        c2, _ = pair_constants(5)
        primes = oracle_primes(200000)
        for root in (1j, -1j):  # chi(2) = i and its conjugate
            chi = {1: 1, 2: root, 4: root ** 2, 3: root ** 3, 0: 0}
            l0 = -sum(chi[a] * a for a in range(1, 5)) / 5
            l1 = -sum(chi[a] * digamma(a / 5) for a in range(1, 5)) / 5
            euler = (1 - chi[0] / 5) * cmath.exp(sum(
                cmath.log(1 - (1 - chi[p % 5]) ** 2 / (p - 1) ** 2)
                for p in primes if p != 5))
            const = l0 * l1 * euler
            for a, b in itertools.permutations(range(1, 5), 2):
                with self.subTest(chi2=root, pair=(a, b)):
                    conj = {r: chi[r].conjugate() for r in chi}
                    want = LOG(TWO_PI / 5) / 2 + 2.5 * (const * (
                        conj[(b - a) % 5] + (conj[b] - conj[a]) / 4)).real
                    self.assertAlmostEqual(c2[a, b], want, delta=2e-5)

    def test_general_identities(self):
        """Diagonal formula, symmetric sum (1.2), c2(a,b) = c2(-b,-a) and sum c2 = 0."""
        for q in (5, 7, 9, 10, 15, 16, 24, 30):
            c2, js = pair_constants(q)
            units = [a for a in range(q) if math.gcd(a, q) == 1]
            phi = len(units)
            primes_q = [p for p in range(2, q + 1) if q % p == 0 and
                        all(p % d for d in range(2, p))]
            diag = ((phi * LOG(q / TWO_PI) + LOG(TWO_PI)) / 2
                    - phi / 2 * sum(LOG(p) / (p - 1) for p in primes_q))
            with self.subTest(q=q):
                self.assertAlmostEqual(math.fsum(c2.values()), 0, places=10)
                self.assertLess(js["max_discarded_imaginary"], 1e-12)
            for a, b in itertools.product(units, repeat=2):
                with self.subTest(q=q, pair=(a, b)):
                    self.assertAlmostEqual(c2[a, b], c2[(-b) % q, (-a) % q], places=12)
                    if a == b:
                        self.assertAlmostEqual(c2[a, a], diag, places=12)
                        continue
                    m = q // math.gcd(q, b - a)
                    fm = [p for p in range(2, m + 1) if m % p == 0 and
                          all(p % d for d in range(2, p))]
                    lam = LOG(fm[0]) if len(fm) == 1 else 0.0
                    phi_m = sum(math.gcd(t, m) == 1 for t in range(m))
                    self.assertAlmostEqual(c2[a, b] + c2[b, a],
                                           LOG(TWO_PI) - phi * lam / phi_m, places=11)

    def test_euler_product_converges(self):
        """The truncated Euler products A_{q,chi}, with their tail correction, give c2 to
        about 1e-8 already at the cutoff 2^16 (without the correction the error is ~1e-6)."""
        for q in (5, 12):
            fine, _ = pair_constants(q)
            js = run_json("predict", "--mod", q, "--at", 1000, "--euler-limit", 2 ** 16)
            coarse = {tuple(p["pair"]): p["c2"] for p in js["pairs"]}
            for pair in fine:
                with self.subTest(q=q, pair=pair):
                    self.assertLess(abs(fine[pair] - coarse[pair]), 5e-8)

    def test_quadratic_character_conjecture(self):
        """Conjecture "quad": sum_{p_n <= x} (p_n/q)(p_{n+1}/q) = -x/(2 log^2 x) log(2 pi
        log x / q) + ..., i.e. the signed sum of the word shares has c1 = -1/2 and
        c2 = -log(2 pi / q) / 2."""
        for q in (3, 7, 11, 13, 101):
            js = run_json("predict", "--mod", q, "--classes", "quadratic", "--at", 1000)
            words = js["cutoffs"][0]["words"]
            sign = {("+1", "+1"): 1, ("-1", "-1"): 1, ("+1", "-1"): -1, ("-1", "+1"): -1}
            c1 = sum(sign[tuple(w["word"])] * Fraction(w["c1_share"]) for w in words)
            c2 = sum(sign[tuple(w["word"])] * w["c2_share"] for w in words)
            with self.subTest(q=q):
                self.assertEqual(c1, Fraction(-1, 2))
                self.assertAlmostEqual(c2, -LOG(TWO_PI / q) / 2, places=11)

    def test_skip_conjecture_from_triples(self):
        """Conjecture "skip" (k = 2): summing the r = 3 constants over the middle residue,
        p_n = a, p_{n+2} = b has li(x)/phi^2 (1 + c / log x) with c = 1/2 for a != b and
        c = -(phi - 1)/2 for a = b, and no loglog x term."""
        for q in (5, 7, 8):
            js = run_json("predict", "--mod", q, "--length", 3, "--at", 1000)
            phi = len(js["labels"])
            words = {tuple(w["word"]): w for w in js["cutoffs"][0]["words"]}
            for a, b in itertools.product(js["labels"], repeat=2):
                c1 = sum(Fraction(words[a, m, b]["c1_share"]) for m in js["labels"])
                c2 = math.fsum(words[a, m, b]["c2_share"] for m in js["labels"])
                with self.subTest(q=q, pair=(a, b)):
                    self.assertEqual(c1, 0)
                    want = -(phi - 1) / 2 if a == b else 0.5
                    self.assertAlmostEqual(c2 * phi ** 2, want, places=10)

    def test_word_shares_match_brute_force(self):
        """The aggregated c2 share of a label word is the mean over its residue tuples of
        the r >= 3 formula of the Main Conjecture."""
        c2, _ = pair_constants(5)
        table = {1: "+1", 4: "+1", 2: "-1", 3: "-1"}
        for r in (2, 3, 4):
            js = run_json("predict", "--mod", 5, "--classes", "quadratic", "--length", r,
                          "--at", 1000)
            got = {tuple(w["word"]): w["c2_share"] for w in js["cutoffs"][0]["words"]}
            want = {w: 0.0 for w in got}
            for tup in itertools.product((1, 2, 3, 4), repeat=r):
                v = sum(c2[tup[i], tup[i + 1]] for i in range(r - 1))
                v += sum(2 * ((r - 1 - j) / 4 - sum(tup[i] == tup[i + j + 1]
                                                    for i in range(r - j - 1))) / j
                         for j in range(1, r - 1))
                want[tuple(table[x] for x in tup)] += v / 4 ** r
            for w in got:
                with self.subTest(r=r, word=w):
                    self.assertAlmostEqual(got[w], want[w], places=12)
            self.assertAlmostEqual(sum(got.values()), 0, places=12)

    def test_quartic_labels_follow_the_residues(self):
        """Quartic mod 5 (2 has symbol i) relabels the residues; -1 = 4 has symbol -1, so the
        symmetry (a, b) -> (-b, -a) becomes (x, y) -> (-y, -x) on symbols."""
        c2, _ = pair_constants(5)
        js = run_json("predict", "--mod", 5, "--classes", "quartic", "--at", 10 ** 6)
        self.assertEqual(js["classes"], {"1": [1], "i": [2], "-1": [4], "-i": [3]})
        words = {tuple(w["word"]): w for w in js["cutoffs"][0]["words"]}
        res = {"1": 1, "i": 2, "-1": 4, "-i": 3}
        neg = {"1": "-1", "-1": "1", "i": "-i", "-i": "i"}
        for (x, y), w in words.items():
            with self.subTest(word=(x, y)):
                self.assertAlmostEqual(w["c2_share"], c2[res[x], res[y]] / 16, places=14)
                opp = words[neg[y], neg[x]]
                self.assertAlmostEqual(w["refined_integral"], opp["refined_integral"],
                                       places=6)


class TestPublishedTables(unittest.TestCase):

    def test_refined_integral_modulus_five(self):
        """The integral (2.16) as described on p. 15 reproduces every refined entry of the
        q = 5 table at 10^9 and 10^12 to the printed precision."""
        js = run_json("predict", "--mod", 5, "--at", 10 ** 9, "--at", 10 ** 12)
        for blk in js["cutoffs"]:
            x = blk["x"]
            got = {tuple(map(int, w["word"])): w["refined_integral"] for w in blk["words"]}
            for (a, b), v in zip(Q5_PAIRS, Q5_REFINED[x]):
                with self.subTest(x=x, pair=(a, b)):
                    unit = Q5_UNIT[x]
                    self.assertLessEqual(abs(got[a, b] - v * 1000 * unit), unit / 2)
                    self.assertAlmostEqual(got[a, b], got[(-b) % 5, (-a) % 5], delta=1e-6 * x)
            self.assertAlmostEqual(sum(got.values()), blk["li"], delta=5)

    def test_refined_integral_moduli_three_four_eight(self):
        for q, table in Q34_REFINED.items():
            js = run_json("predict", "--mod", q, *[a for x in table for a in ("--at", x)])
            for blk in js["cutoffs"]:
                got = {tuple(map(int, w["word"])): w["refined_integral"] for w in blk["words"]}
                for pair, v in zip([(1, 1), (1, q - 1)], table[blk["x"]]):
                    with self.subTest(q=q, x=blk["x"], pair=pair):
                        unit = 10 ** (math.floor(math.log10(v)) - 3)  # 4 significant digits
                        self.assertLessEqual(abs(got[pair] - v), unit / 2)
        js = run_json("predict", "--mod", 8, *[a for x in Q8_REFINED for a in ("--at", x)])
        for blk in js["cutoffs"]:
            got = {tuple(map(int, w["word"])): w["refined_integral"] for w in blk["words"]}
            for b, v in zip((1, 3, 5, 7), Q8_REFINED[blk["x"]]):
                with self.subTest(q=8, x=blk["x"], pair=(1, b)):
                    unit = 10 ** (math.floor(math.log10(v)) - 3)
                    self.assertLessEqual(abs(got[1, b] - v), unit / 2)

    def test_signed_discrepancies_at_one_billion(self):
        """Observed counts below 10^9 against the three predictions, aggregated by the
        quadratic character: each model overpredicts repeats, and adding c2 to the
        asymptotic formula or refining it to (2.16) moves the prediction toward the data."""
        act = {(a, b): BILLION[a - 1][b - 1] for a in range(1, 5) for b in range(1, 5)}
        for (a, b), v in zip(Q5_PAIRS, Q5_ACTUAL[10 ** 9]):
            self.assertEqual(round(act[a, b] / 1e6, 3), v)  # the paper's Actual row
        js = run_json("predict", "--mod", 5, "--at", 10 ** 9)
        rows = {tuple(map(int, w["word"])): w for w in js["cutoffs"][0]["words"]}
        repeats = [(a, b) for a in range(1, 5) for b in range(1, 5)
                   if (a in (1, 4)) == (b in (1, 4))]
        obs = sum(act[k] for k in repeats)
        pred = {key: sum(rows[k][key] for k in repeats)
                for key in ("uniform", "asymptotic_first_order", "asymptotic_with_c2",
                            "refined_integral")}
        self.assertEqual(obs, 22991545)
        self.assertLess(obs, pred["refined_integral"])
        self.assertLess(pred["refined_integral"], pred["asymptotic_with_c2"])
        self.assertLess(pred["asymptotic_with_c2"], pred["asymptotic_first_order"])
        self.assertLess(pred["asymptotic_first_order"], pred["uniform"])
        self.assertAlmostEqual(pred["refined_integral"], 23267004.3, delta=1)


@unittest.skipUnless(os.environ.get("ROKICKI_SLOW_TESTS"), "set ROKICKI_SLOW_TESTS=1")
class TestOneBillion(unittest.TestCase):

    def test_counts_below_one_billion(self):
        js = run_json("transitions", "--mod", 5, "--range", "0:10^9")
        obs = {tuple(map(int, w["word"])): w["observed"] for w in js["total"]["words"]}
        self.assertEqual([[obs[a, b] for b in range(1, 5)] for a in range(1, 5)], BILLION)
        self.assertEqual(js["total"]["tuples"], 50847534 - 1)


class TestRangePredictions(unittest.TestCase):

    RANGES = ("--range", "0:10^6", "--range", "10^6:2*10^6")

    def test_columns_and_normalisation(self):
        js = run_json("transitions", "--mod", 5, "--classes", "quadratic", *self.RANGES)
        repeats = [("+1", "+1"), ("-1", "-1")]
        for r, want, first in zip(js["ranges"], (33819, 30647), (35311.18, 31926.91)):
            words = {tuple(w["word"]): w for w in r["words"]}
            obs = sum(words[k]["observed"] for k in repeats)
            self.assertEqual(obs, want)
            self.assertAlmostEqual(sum(words[k]["predicted_first_order"] for k in repeats),
                                   first, places=1)
            self.assertAlmostEqual(math.fsum(w["c2_share"] for w in r["words"]), 0, places=14)
            for w in r["words"]:
                pred = r["tuples"] * (float(Fraction(w["uniform_share"]))
                                      + float(Fraction(w["c1_share"])) * r["mean_loglog_over_log"]
                                      + w["c2_share"] * r["mean_inverse_log"])
                self.assertAlmostEqual(w["predicted_with_c2"], pred, places=2)
                self.assertAlmostEqual(w["observed_minus_predicted_with_c2"],
                                       w["observed"] - w["predicted_with_c2"], places=2)
            # c2 moves every aggregated repeat prediction toward the data, which stays below
            first_gap = obs - sum(words[k]["predicted_first_order"] for k in repeats)
            c2_gap = obs - sum(words[k]["predicted_with_c2"] for k in repeats)
            asym1 = obs - sum(words[k]["asymptotic_first_order"] for k in repeats)
            asym2 = obs - sum(words[k]["asymptotic_with_c2"] for k in repeats)
            refined = obs - sum(words[k]["refined_integral"] for k in repeats)
            self.assertTrue(first_gap < c2_gap < 0)
            self.assertTrue(asym1 < asym2 < 0)
            self.assertTrue(asym2 < refined < 0)

    def test_cumulative_predictions_are_coherent(self):
        """Asymptotic and refined predictions are differences at the cutoffs, so the two
        ranges add up to one run over [0, 2 * 10^6); the asymptotic column is checked
        against li computed here by quadrature."""
        args = ("transitions", "--mod", 5, "--classes", "quartic")
        two = run_json(*args, *self.RANGES)
        one = run_json(*args, "--range", "0:2*10^6")
        for a, b in zip(two["total"]["words"], one["total"]["words"]):
            for key in ("asymptotic_first_order", "asymptotic_with_c2", "refined_integral"):
                with self.subTest(word=a["word"], key=key):
                    self.assertAlmostEqual(a[key], b[key], delta=0.002)

        def li(x, steps=200000):  # li(2) + int_2^x dt / log t, Simpson in u = log t
            ua, ub = LOG(2), LOG(x)
            h = (ub - ua) / steps
            f = [math.exp(ua + i * h) / (ua + i * h) for i in range(steps + 1)]
            return 1.0451637801174928 + h / 3 * (f[0] + f[-1] + 4 * math.fsum(f[1:-1:2])
                                                 + 2 * math.fsum(f[2:-1:2]))

        def big_f(w, x):
            lx = LOG(x)
            return li(x) * (float(Fraction(w["uniform_share"]))
                            + float(Fraction(w["c1_share"])) * LOG(lx) / lx
                            + w["c2_share"] / lx)

        r = two["ranges"][1]
        for w in r["words"]:
            with self.subTest(word=w["word"]):
                self.assertAlmostEqual(w["asymptotic_with_c2"],
                                       big_f(w, 2 * 10 ** 6) - big_f(w, 10 ** 6), delta=0.01)

    def test_text_output(self):
        out = run("transitions", "--mod", 5, "--classes", "quadratic",
                  "--range", "0:10^5").stdout
        for text in ("LO-S first order", "c2 term is omitted", "LO-S with c2",
                     "asymptotic c1+c2", "refined (2.16)"):
            self.assertIn(text, out)
        out = run("predict", "--mod", 5, "--classes", "quadratic", "--at", "10^9").stdout
        self.assertIn("| +1 +1 | 1/4 | -1/8 | -0.028555 |", out)
        self.assertIn("refined (2.16)", out)

    def test_exact_sums_over_first_primes(self):
        primes = [p for p in oracle_primes(30000) if p != 5]
        js = run_json("transitions", "--mod", 5, "--segment-size", 97,
                      "--range", "0:10007", "--range", "10007:29000")
        for (lo, hi), r in zip([(0, 10007), (10007, 29000)], js["ranges"]):
            firsts = [p for p in primes if lo <= p < hi]
            self.assertEqual(r["loglog_over_log_sum"],
                             math.fsum(LOG(LOG(p)) / LOG(p) for p in firsts))
            self.assertEqual(r["inverse_log_sum"], math.fsum(1 / LOG(p) for p in firsts))
        firsts = [p for p in primes if p < 29000]
        self.assertEqual(js["total"]["inverse_log_sum"], math.fsum(1 / LOG(p) for p in firsts))

    def test_scope_and_rejections(self):
        js = run_json("words", "--mod", 5, "--length", 3, "--range", "0:10^4")
        self.assertTrue(all(w["refined_integral"] is None for w in js["total"]["words"]))
        self.assertTrue(all(w["c2_share"] is not None for w in js["total"]["words"]))
        js = run_json("transitions", "--mod", 37, "--classes", "quadratic", "--range", "0:10^4")
        self.assertTrue(all(w["refined_integral"] is None for w in js["total"]["words"]))
        js = run_json("transitions", "--mod", 1009, "--classes", "quadratic",
                      "--range", "0:10^4")
        self.assertTrue(all(w["c2_share"] is None and w["predicted_with_c2"] is None
                            for w in js["total"]["words"]))
        for args in (("predict", "--at", 50), ("predict", "--at", "10^19"),
                     ("predict", "--mod", 1009), ("predict", "--length", 0),
                     ("predict", "--range", "0:10"), ("transitions", "--euler-limit", 10)):
            with self.subTest(args=args):
                proc = run(*args, check=False)
                self.assertEqual(proc.returncode, 2)
                self.assertNotIn("Traceback", proc.stderr)


if __name__ == "__main__":
    unittest.main()
