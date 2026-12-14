#!/usr/bin/env python3
"""Check the first seven selected prime pairs against literal digit deletions.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""
import importlib.util
from bisect import bisect_left
from itertools import product
from math import isqrt, prod
from pathlib import Path


def main():
    source = Path(__file__).resolve().parents[1] / "scripts" / "consecutive_primes.py"
    spec = importlib.util.spec_from_file_location("_rokicki_primes", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    primes = list(module.primes_from(3, 1_000_000))
    bits = [int(p % 4 == 3) for p in primes]
    slots = []
    cutoff = 0
    print("k cutoff output source p q label")
    for k in range(7):
        m = next(m for m in range(cutoff, len(bits) - k - 1)
                 if bits[m+k:m+k+2] == [1, 0])
        label = min(isqrt(k), k - isqrt(k)**2)
        print(k, cutoff, m, m+k, primes[m+k], primes[m+k+1], label)
        slots.append(m)
        cutoff = (k+2)*(m+1) + k

    print("mask exponent (first two chosen pairs)")
    for mask in product((0, 1), repeat=2):
        b = 4 * prod(primes[slots[k]+k+bit] for k, bit in enumerate(mask))
        print("".join(map(str, mask)), b)

    size = slots[-1] + 1
    starts = [m + bisect_left(slots, m) for m in range(size)]
    for mask in product((0, 1), repeat=len(slots)):
        dropped = {m+k+mask[k] for k, m in enumerate(slots)}
        kept = [j for j in range(size+len(slots)) if j not in dropped]
        selected = starts.copy()
        for m, bit in zip(slots, mask):
            selected[m] += 1-bit
        b = 4 * prod(primes[j] for j in dropped)
        assert kept == [j for j in range(size+len(slots)) if b % primes[j]]
        assert kept == selected
        digits = [bits[j] for j in kept]
        value = int("".join(map(str, digits)), 2)
        if not any(mask):
            baseline, base_value = digits, value
        ones = [m for m, bit in zip(slots, mask) if bit]
        assert [m for m in range(size) if baseline[m] != digits[m]] == ones
        assert value - base_value == sum(1 << (size-1-m) for m in ones)
    print(f"All {2**len(slots)} masks verified on {size} output bits.")


if __name__ == "__main__":
    main()
