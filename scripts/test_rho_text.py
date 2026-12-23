"""Exercise the text checks on synthetic output without importing the numerical scripts.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from rho_text import REFERENCES, parse_output, references  # noqa: E402


SAMPLE = """a(2..12) = [terms]
using primes p_2..p_index (p_index = prime):
  rho >= 8
  rho <  9
  rho =  8.8...
binary expansion: 0.bits...
  a(10)/2^9 = 8
  a(20)/2^19 = 8
  a(30)/2^29 = 8
  a(40)/2^39 = 8
"""


class TestText(unittest.TestCase):
    """Reject missing, duplicated and corrupted fields in otherwise complete text."""

    def test_output(self):
        """Both prime labels, the prime value, binary string and partial sums must match."""
        args = ("index", "prime", "bits")
        self.assertEqual(parse_output(SAMPLE, *args)[2], "8.8")
        self.assertIsNone(parse_output(SAMPLE.replace("  rho =  8.8...\n", ""), *args)[2])
        for token in ("..p_index", "(p_index", " = prime", "bits", "2^19", "a(40)"):
            with self.subTest(token=token), self.assertRaises(ValueError):
                parse_output(SAMPLE.replace(token, "wrong"), *args)
        for line in SAMPLE.splitlines(keepends=True):
            with self.subTest(line=line), self.assertRaises(ValueError):
                parse_output(SAMPLE + line, *args)

    def test_prefixes(self):
        """Match prefixes by context even when their first fractional digit is wrong."""
        text = (
            "    ρ = Σ sample = 0.88888888888888888…\n"
            "and that the values `0.99999999999999999…`\n"
            "blueprint) and `0.999999999999…`\n"
        )
        contexts = REFERENCES["README.md"]
        self.assertEqual(references(text, contexts)[0], ("0.88888888888888888", False))
        for line in text.splitlines(keepends=True):
            for replacement in ("", line + line, line.replace(".", ".x")):
                with self.subTest(line=line, replacement=replacement), self.assertRaises(ValueError):
                    references(text.replace(line, replacement), contexts)

    def test_single_references(self):
        """A missing statement in one file cannot be offset by a copy in another."""
        for name, contexts in REFERENCES.items():
            if len(contexts) != 1:
                continue
            if name.startswith("Comparator/"):
                text = "**Rokicki's constant** is sample ≈ 0.888888888888…"
            else:
                text = "*Computed digits.* The decimal prefix $`0.88888888888888888\\ldots` "
            with self.subTest(file=name):
                self.assertEqual(len(references(text, contexts)), 1)
                for malformed in ("", text + "\n" + text, text.replace(".", ".x")):
                    with self.assertRaises(ValueError):
                        references(malformed, contexts)

    def test_binary(self):
        """Distinguish the binary example from the decimal contexts beside it."""
        text = (
            "$$`\\rho = sample = 0.99999999999999999\\ldots,\n"
            "whose binary expansion `0.0000000000…`\n"
            "/-- **Rokicki's constant** `ρ = 0.88888888888888888…`\n"
        )
        contexts = REFERENCES["RokickiConstant/Defs.lean"]
        self.assertEqual(references(text, contexts)[1], ("0.0000000000", True))
        with self.assertRaises(ValueError):
            references(text.replace(".000", ".x00"), contexts)


if __name__ == "__main__":
    unittest.main()
