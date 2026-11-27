"""Command-line tests of scripts/error_discrepancy.py (finite mean and star discrepancy of the
normalized errors E_j = {2^j rho}).

Every check runs the script as a user does (one subprocess per invocation). The oracle here is
independent of the script: primes by trial division (no sieve), each E_j enclosed by its 256-bit
dyadic interval, and the star discrepancy evaluated from its definition, as the supremum of
|F(t) - t| with F(t) = #{i : E_i < t} / n counted directly, at both sides of every jump of F.
The 10^6 figures are those of research/error-and-character-experiments.md, computed there by a
separate program.

The certificate at 10^9 sieves 5 * 10^7 primes twice; it runs only when the environment
variable ROKICKI_SLOW_TESTS is set.

Run with:  python3 -m unittest discover -s tests -v

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
"""

import bisect
import itertools
import json
import os
import resource
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / "scripts" / "error_discrepancy.py"
SLOW = bool(os.environ.get("ROKICKI_SLOW_TESTS"))
PREC = 256  # oracle bits per point


def run(*args, check=True):
    proc = subprocess.run([sys.executable, "-I", str(SCRIPT), *map(str, args)],
                          capture_output=True, text=True, timeout=3600)
    if check and proc.returncode != 0:
        raise AssertionError(f"error_discrepancy.py {args} failed:\n{proc.stderr}")
    return proc


def run_json(*args):
    return json.loads(run(*args, "--json").stdout)


def fr(text):
    return Fraction(text)


def oracle_odd_primes(limit):
    """Odd primes < limit by trial division (deliberately not a sieve)."""
    ps = []
    for k in range(3, limit, 2):
        if all(k % p for p in itertools.takewhile(lambda p: p * p <= k, ps)):
            ps.append(k)
    return ps


ODD = oracle_odd_primes(60000)
DIGITS = [1 if p % 4 == 3 else 0 for p in ODD]


def word(j, bits=PREC):
    """The integer with binary digits d_j, ..., d_(j + bits - 1)."""
    assert j + bits <= len(DIGITS), "oracle prime list too short"
    return int("".join(map(str, DIGITS[j:j + bits])), 2)


def oracle(n):
    """Rational approximations e_j of E_j (|e_j - E_j| < 2^-PREC), the star discrepancy of
    the e_j from the definition, its maximizing jump, and the mean."""
    q = 1 << PREC
    e = [Fraction(2 * word(j) + 1, 2 * q) for j in range(n)]
    srt = sorted(e)
    assert len(set(srt)) == n, "points not separated at oracle precision"
    best = (Fraction(0), None, None)  # t = 0 and t = 1 give |F(t) - t| = 0
    for j, t in enumerate(e):
        below = bisect.bisect_left(srt, t)  # F(t) n: points strictly below t
        at_or_below = bisect.bisect_right(srt, t)  # n F(t+) : the limit from the right
        left = t - Fraction(below, n)  # |F(t) - t| at the jump (F(t) <= t side)
        right = Fraction(at_or_below, n) - t  # limit of F(s) - s as s decreases to t
        for value, side in ((abs(left), "left"), (abs(right), "right")):
            if value > best[0]:
                best = (value, j, side)
    mean = sum(e) / n
    return {"D": best[0], "index": best[1], "side": best[2], "mean": mean,
            "tol": Fraction(n + 1, q)}


class SmallSamples(unittest.TestCase):

    def check_sample(self, out, n, args):
        orc = oracle(n)
        dd = out["discrepancy"]
        lo, hi = fr(dd["lower"]), fr(dd["upper"])
        self.assertEqual(out["n"], n, args)
        self.assertEqual(out["last_prime"], ODD[n - 1], args)
        self.assertEqual(out["ones"], sum(DIGITS[:n]), args)
        self.assertLess(lo - orc["tol"], orc["D"], args)
        self.assertLess(orc["D"], hi + orc["tol"], args)
        self.assertLessEqual(hi - lo, Fraction(1, 2 ** out["bits"]), args)
        if dd["certified"]:
            w = dd["winner"]
            self.assertEqual((w["index"], w["side"]), (orc["index"], orc["side"]), args)
            self.assertEqual(w["first_prime"], ODD[w["index"]], args)
            # The rank counts the oracle points strictly below the winner.
            e = [word(j) for j in range(n)]
            self.assertEqual(w["rank0"], sum(v < e[w["index"]] for v in e), args)
            self.assertEqual(w["word"], word(w["index"], out["bits"]), args)
        m = out["mean"]
        self.assertLess(fr(m["lower"]) - orc["tol"], orc["mean"], args)
        self.assertLess(orc["mean"], fr(m["upper"]) + orc["tol"], args)
        self.assertEqual(fr(m["upper"]) - fr(m["lower"]), Fraction(2, n * 2 ** out["bits"]))
        return orc

    def test_cutoffs_against_trial_division(self):
        for cutoff in [4, 5, 6, 8, 12, 14, 100, 1000, 4567, 20000]:
            out = run_json("--cutoff", cutoff)
            n = sum(1 for p in ODD if p < cutoff)
            self.check_sample(out, n, cutoff)
            self.assertTrue(out["discrepancy"]["certified"], cutoff)

    def test_first_primes_and_all_successor_digits(self):
        # Small counts make the last points depend on primes beyond the sample.
        for count in [1, 2, 3, 4, 5, 7, 15, 16, 17, 31, 64, 65, 200]:
            for bits, coarse in [(64, 16), (20, 4), (17, 16)]:
                out = run_json("--primes", count, "--bits", bits, "--coarse-bits", coarse)
                self.check_sample(out, count, (count, bits, coarse))

    def test_single_point(self):
        # D_1 = max(1 - rho, rho) = rho, the value E_0 - 0/1 at the jump.
        out = run_json("--cutoff", 4)
        w = out["discrepancy"]["winner"]
        self.assertEqual((w["index"], w["side"], w["rank0"], w["formula"]),
                         (0, "left", 0, "D = E_0 - 0/1"))

    def test_three_point_hand_check(self):
        # The prefix 10110 gives 2/3 < rho < 3/4; then D_3 = 2 rho - 1 = E_1 and
        # M_3 = (7 rho - 3) / 3.
        self.assertEqual(DIGITS[:5], [1, 0, 1, 1, 0])
        out = run_json("--primes", 3)
        w = out["discrepancy"]["winner"]
        self.assertEqual((w["index"], w["side"], w["rank0"], w["slope_sign"]),
                         (1, "left", 0, "+"))
        q = 1 << PREC
        r_lo, r_hi = Fraction(word(0), q), Fraction(word(0) + 1, q)
        dd, m = out["discrepancy"], out["mean"]
        self.assertTrue(fr(dd["lower"]) < 2 * r_hi - 1 and 2 * r_lo - 1 < fr(dd["upper"]))
        self.assertTrue(fr(m["lower"]) < (7 * r_hi - 3) / 3 and (7 * r_lo - 3) / 3 < fr(m["upper"]))
        self.assertEqual(run_json("--cutoff", 8)["discrepancy"], dd)

    def test_low_precision_keeps_a_valid_enclosure(self):
        # At 10^6, 16-bit words put the leading point in a group of two, 17-bit words isolate it
        # without separating it from its rivals, and 18 bits certify it.
        exact = run_json("--cutoff", "10^6")["discrepancy"]
        value_lo, value_hi = fr(exact["lower"]), fr(exact["upper"])
        expected = {16: (False, False, 2), 17: (False, False, 1), 18: (True, True, 1)}
        for bits, (certified, separated, size) in expected.items():
            out = run_json("--cutoff", "10^6", "--bits", bits)["discrepancy"]
            lo, hi = fr(out["lower"]), fr(out["upper"])
            self.assertEqual((out["certified"], out["separated"], out["leader"]["group_size"]),
                             (certified, separated, size), bits)
            self.assertLessEqual(lo, value_lo, bits)
            self.assertGreaterEqual(hi, value_hi, bits)
            self.assertLessEqual(hi - lo, Fraction(1, 2 ** bits), bits)
            if certified:
                self.assertEqual(out["winner"]["index"], 8159)
            else:
                self.assertIsNone(out["winner"], bits)
                self.assertLess(fr(out["margin"]), 0, bits)
        text = run("--cutoff", "10^6", "--bits", 16).stdout
        self.assertIn("not certified: the leading candidate is not separated", text)

    def test_coarse_bins_do_not_change_the_answer(self):
        ref = run_json("--cutoff", 30000)["discrepancy"]
        for coarse in [1, 2, 8, 12, 20, 24]:
            out = run_json("--cutoff", 30000, "--coarse-bits", coarse)["discrepancy"]
            for key in ["lower", "upper", "certified", "winner"]:
                self.assertEqual(out[key], ref[key], (coarse, key))

    def test_histogram(self):
        out = run_json("--cutoff", 20000, "--histogram", 8)
        n = out["n"]
        expected = [0] * 256
        for j in range(n):
            expected[word(j, 8)] += 1
        self.assertEqual(out["histogram"], expected)

    def test_text_output(self):
        text = run("--cutoff", 1000).stdout
        self.assertIn("sample: n = 167 odd primes, last 997", text)
        self.assertIn("certified: D = ", text)
        self.assertIn("< D_n <", text)


class MillionRegression(unittest.TestCase):

    def test_discrepancy_at_one_million(self):
        out = run_json("--cutoff", "10^6")
        dd = out["discrepancy"]
        self.assertEqual((out["n"], out["ones"], out["last_prime"]), (78497, 39322, 999983))
        self.assertTrue(dd["certified"])
        w = dd["winner"]
        self.assertEqual((w["index"], w["rank1"], w["side"], w["slope_sign"], w["first_prime"]),
                         (8159, 7439, "left", "+", 83617))
        self.assertEqual(w["formula"], "D = E_8159 - 7438/78497")
        self.assertEqual(w["word"], 2612728999570026392)
        self.assertEqual(w["word"] >> 16, 39867080681915)  # the 48-bit prefix of the note
        self.assertEqual(fr(dd["lower"]), Fraction(8485563232374589596627,
                                                   181001758694247334150144))
        self.assertEqual(fr(dd["upper"]), Fraction(67884505858996716851513,
                                                   1448014069553978673201152))
        self.assertTrue(dd["lower_decimal"].startswith("0.04688110929744"))
        self.assertTrue(dd["upper_decimal"].startswith("0.04688110929744"))
        self.assertGreater(fr(dd["margin"]), Fraction(69, 10 ** 7))
        self.assertGreaterEqual(fr(dd["margin_refined"]), fr(dd["margin"]))

    def test_mean_at_one_million_with_32_bits(self):
        m = run_json("--cutoff", "10^6", "--bits", 32)["mean"]
        self.assertEqual(fr(m["lower"]), Fraction(168886187078945, 337142047834112))
        self.assertEqual(fr(m["upper"]), Fraction(168886187078947, 337142047834112))
        self.assertEqual(m["vs_half"], "above")

    def test_48_bits_as_in_the_note(self):
        dd = run_json("--cutoff", "10^6", "--bits", 48)["discrepancy"]
        self.assertTrue(dd["certified"])
        self.assertEqual(dd["winner"]["word"], 39867080681915)
        # Against every refined competitor the gap exceeds 0.00000866, as the note states.
        self.assertGreater(fr(dd["margin_refined"]), Fraction(866, 10 ** 8))


class FirstMeanBelowHalf(unittest.TestCase):

    def test_scan(self):
        out = run_json("--first-mean-below-half")
        self.assertEqual((out["status"], out["n"], out["prime"], out["lead"]),
                         ("found", 2942, 26833, 0))
        self.assertEqual((out["next_word"], out["rho_word"], out["max_bits_used"]), (4, 5, 3))
        zeros = [(e["n"], e["next_word"]) for e in out["near"] if e["lead"] == 0]
        ones = [e for e in out["near"] if e["lead"] == 1]
        self.assertEqual(zeros, [(2, 6), (6, 6), (12, 6), (88, 7)])
        self.assertEqual(len(ones), 20)
        self.assertTrue(all(e["next_word"] >= 2 for e in ones))

    def test_scan_against_oracle(self):
        # Independent: the means from 256-bit point enclosures, compared with 1/2 directly.
        q = 1 << PREC
        total = Fraction(0)
        found = None
        for n in range(1, 4000):
            total += Fraction(2 * word(n - 1) + 1, 2 * q)
            gap = total / n - Fraction(1, 2)
            self.assertGreater(abs(gap), Fraction(1, 2 ** 100))
            if gap < 0:
                found = n
                break
        self.assertEqual(found, 2942)
        self.assertEqual(ODD[found - 1], 26833)
        out = run_json("--first-mean-below-half", "--limit", 2941)
        self.assertEqual(out["status"], "none")

    def test_escalating_lookahead(self):
        # One lookahead bit cannot decide every prefix; the scan adds bits as needed.
        out = run_json("--first-mean-below-half", "--lookahead", 1)
        self.assertEqual((out["n"], out["prime"]), (2942, 26833))
        self.assertGreater(out["max_bits_used"], 1)


class BadArguments(unittest.TestCase):

    def test_rejected(self):
        for args in [[], ["--cutoff", 3], ["--cutoff", 2], ["--primes", 0],
                     ["--cutoff", 100, "--bits", 8], ["--cutoff", 100, "--coarse-bits", 0],
                     ["--cutoff", 100, "--coarse-bits", 25, "--bits", 64],
                     ["--cutoff", 100, "--histogram", 17], ["--cutoff", "ten"],
                     ["--cutoff", "10^99"], ["--cutoff", 100, "--primes", 5],
                     ["--first-mean-below-half", "--lookahead", 0],
                     ["--first-mean-below-half", "--lookahead", 9, "--max-lookahead", 8]]:
            proc = run(*args, check=False)
            self.assertEqual(proc.returncode, 2, args)
            self.assertIn("error", proc.stderr, args)


@unittest.skipUnless(SLOW, "set ROKICKI_SLOW_TESTS to run the 10^9 certificate")
class BillionRegression(unittest.TestCase):

    def test_certificate_at_one_billion(self):
        before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        out = run_json("--cutoff", "10^9", "--histogram", 8)
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        # ru_maxrss is in bytes on macOS and in kilobytes on Linux.
        peak_bytes = peak if sys.platform == "darwin" else 1024 * peak
        if peak > before:
            self.assertLess(peak_bytes, 400 * 2 ** 20)
        dd = out["discrepancy"]
        self.assertEqual((out["n"], out["last_prime"]), (50847533, 999999937))
        self.assertTrue(dd["certified"])
        w = dd["winner"]
        self.assertEqual((w["index"], w["rank1"], w["side"], w["slope_sign"]),
                         (21488264, 5645904, "left", "+"))
        self.assertEqual(w["word"], 2614662439321291338)
        self.assertEqual(fr(dd["lower"]), Fraction(14400303480630440157069953,
                                                   468985714015250429104881664))
        self.assertEqual(fr(dd["upper"]), Fraction(28800606961260880364987439,
                                                   937971428030500858209763328))
        self.assertEqual(sum(out["histogram"]), 50847533)
        self.assertEqual(out["histogram"][:3], [62383, 89675, 110905])


if __name__ == "__main__":
    unittest.main()
