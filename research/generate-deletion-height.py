#!/usr/bin/env python3
"""Emit untrusted row proposals and fixed proof terms for the all-mask quadratic test.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import polynomial_height as height


def rows():
    n = 11138
    slots = (0, 2, 11, 51, 263, 1589)
    bits = format(height.prime_prefix(n + 6), f"0{n+6}b")
    for mask in product((0, 1), repeat=6):
        dropped = {slot + k + mask[k] for k, slot in enumerate(slots)}
        word = int("".join(b for i, b in enumerate(bits) if i not in dropped), 2)
        qs = height.generate(n, 2, word)
        certified, _ = height.verify_rows(word, n, qs)
        if certified < 2**3690:
            raise ArithmeticError("insufficient accuracy in proposed rows")
        yield mask, qs


def generate(proposals):
    print("""import research.DeletionCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RokickiConstant.SparseDeletion""")
    for i, (mask, qs) in enumerate(proposals):
        args = " ".join("true" if b else "false" for b in mask)
        entries = ", ".join(hex(q) for q in qs)
        print(f"""
private theorem checked{i} : intervalExclusion (maskWord {args}) :=
  intervalExclusion_of_rows ![{entries}] (by decide +kernel)""")
    print("""
theorem quadraticMaskLaw_proof : quadraticMaskLaw := by
  apply quadraticMask_of_intervals
  rintro (_|_) (_|_) (_|_) (_|_) (_|_) (_|_)""")
    for i in range(64):
        print(f"  · exact checked{i}")
    print("""
#print axioms quadraticMaskLaw_proof

end RokickiConstant.SparseDeletion""")


if __name__ == "__main__":
    generate(rows())
