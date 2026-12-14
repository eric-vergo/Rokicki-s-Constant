#!/usr/bin/env python3
"""Exclude bounded-height polynomial roots from every switched reading.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import polynomial_height as height


def slots_and_bits():
    # Independent of the segmented sieve in polynomial_height.prime_prefix.
    primes = [n for n in range(3, 118170, 2)
              if all(n % d for d in range(3, isqrt(n) + 1, 2))]
    digits = "".join(str((p % 4) // 2) for p in primes)
    assert int(digits, 2) == height.prime_prefix(len(digits))
    slots = []
    cutoff = 0
    for k in range(7):
        m = digits.index("10", cutoff+k) - k
        slots.append(m)
        cutoff = (k+2)*(m+1) + k
    assert slots == [0, 2, 11, 51, 263, 1589, 11138]
    return slots, digits


def verify_rational(prefix, bits, qs, bound):
    """Recompute the closed-interval bounds and check rank modulo two."""
    lo, hi = Fraction(prefix, 2**bits), Fraction(prefix+1, 2**bits)
    powers = [(lo**j, hi**j) for j in range(len(qs))]
    pivots = {}
    for q in qs:
        assert q > 0
        parity = 0
        error = 0
        for j, (left, right) in enumerate(powers):
            nearest = round(q*left)
            parity |= (nearest % 2) << j
            error += max(abs(q*left-nearest), abs(q*right-nearest))
        assert error*bound < 1
        while parity:
            i = parity.bit_length()
            if i not in pivots:
                pivots[i] = parity
                break
            parity ^= pivots[i]
    assert len(pivots) == len(qs)


def controls():
    """In each closed interval an explicit height-one or height-two root must survive."""
    bits = 24
    half = 1 << (bits-1)
    golden = (isqrt(5 << (2*bits)) - (1 << bits)) // 2
    for prefix, bound, coeffs in [(golden, 1, (-1, 1, 1)),
                                  (half, 2, (-1, 2, 0)),
                                  (half-1, 2, (-1, 2, 0))]:
        def value(n):
            x = Fraction(n, 2**bits)
            return sum(c*x**i for i, c in enumerate(coeffs))
        assert value(prefix) <= 0 <= value(prefix+1)
        qs = height.generate(bits, 2, prefix)
        try:
            certified, _ = height.verify_rows(prefix, bits, qs)
        except ValueError:
            pass
        else:
            assert certified < bound
        try:
            verify_rational(prefix, bits, qs, bound)
        except AssertionError:
            continue
        raise AssertionError("a known root was incorrectly excluded")
    print("Quadratic interior and both rational endpoint controls passed.")


def check(degree, bits, exponent, slots, digits):
    assert bits <= slots[-1]
    active = [m for m in slots if m < bits]
    minimum = None
    for mask in product((0, 1), repeat=len(active)):
        dropped = {m+k+bit for k, (m, bit) in enumerate(zip(active, mask))}
        kept = "".join(c for j, c in enumerate(digits[:bits+len(active)]) if j not in dropped)
        assert len(kept) == bits
        prefix = int(kept, 2)
        qs = height.generate(bits, degree, prefix)
        value, det = height.verify_rows(prefix, bits, qs)
        assert value >= 2**exponent and abs(det) == 1
        verify_rational(prefix, bits, qs, 2**exponent)
        minimum = min(value, minimum) if minimum is not None else value
    print(f"degree <= {degree}, {bits} bits, {2**len(active)} masks, "
          f"height <= 2^{exponent}, minimum floor-log2 bound {minimum.bit_length()-1}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks")
    controls()
    data = slots_and_bits()
    for row in [(8, 512, 40), (6, 512, 60), (4, 1024, 192),
                (3, 2048, 500), (2, 11138, 3690)]:
        check(*row, *data)
