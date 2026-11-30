"""Exercise the integer-polynomial relation certificate through the command line."""

# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts" / "polynomial_height.py"
sys.path.insert(0, str(CLI.parent))
from polynomial_height import determinant, prime_prefix, verify_rows


class PolynomialHeightTest(unittest.TestCase):
    def test_prime_prefix_and_small_exact_certificate(self):
        primes = [p for p in range(3, 98, 2) if all(p % k for k in range(2, math.isqrt(p) + 1))]
        prefix = int("".join(str(int(p % 4 == 3)) for p in primes), 2)
        self.assertEqual((len(primes), prefix, prime_prefix(24)), (24, 11750764, 11750764))
        self.assertEqual(verify_rows(prefix, 24, [12500, 26749, 42480]), (110, -1))

    def test_rank_and_planted_real_algebraic_root(self):
        self.assertEqual(determinant([[0, 2, 3], [1, 4, 0], [2, 1, 5]]), -31)
        # alpha = sqrt(2)-1 satisfies -1+2*alpha+alpha^2=0.
        bits = 80
        scale = 1 << bits
        prefix = math.isqrt(2 * scale**2) - scale
        q_values = [169, 408, 985]
        rows = [[169, 70, 29], [408, 169, 70], [985, 408, 169]]
        self.assertTrue(all(-q + 2 * r + s == 0 for q, r, s in rows))
        with patch("polynomial_height.determinant", wraps=determinant) as check_rank:
            with self.assertRaisesRegex(ValueError, "linearly dependent"):
                verify_rows(prefix, bits, q_values)
            check_rank.assert_called_once_with(rows)

    def test_generate_verify_and_reject_exaggerated_height(self):
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "witness.json"
            cmd = [sys.executable, "-B", str(CLI)]
            subprocess.run(cmd + ["generate", "--bits", "24", "--degree", "2",
                                  "--output", str(file)], check=True, capture_output=True)
            checked = subprocess.run(cmd + ["verify", str(file)], check=True, capture_output=True,
                                     text=True)
            self.assertIn("degree 2, max height 10^2", checked.stdout)
            witness = json.loads(file.read_text())
            witness["height_exponent"] = 3
            file.write_text(json.dumps(witness))
            bad = subprocess.run(cmd + ["verify", str(file)], capture_output=True, text=True)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("row errors do not justify", bad.stderr)

    def test_all_published_witnesses(self):
        paths = sorted((ROOT / "research/certificates/polynomial-height").glob("degree-*.json"))
        self.assertEqual(len(paths), 11)
        run = subprocess.run([sys.executable, "-B", str(CLI), "verify", *map(str, paths)],
                             capture_output=True, text=True, check=True)
        self.assertEqual(len(run.stdout.splitlines()), 11)


if __name__ == "__main__":
    unittest.main()
