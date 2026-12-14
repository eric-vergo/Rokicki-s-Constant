#!/usr/bin/env python3
"""Test whether leading prime digits are a product of powers of three and five."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from consecutive_primes import primes_from


def main():
    height = 4096
    primes = itertools.islice(primes_from(3, segment=65536), height)
    digits = int("".join("1" if p % 4 == 3 else "0" for p in primes), 2)
    if digits.bit_length() != height:
        raise ArithmeticError("the initial bit must be one")
    best = {}
    count = 0
    m, three = 0, 1
    while three.bit_length() <= height:
        k, value = 0, three
        while (n := value.bit_length()) <= height:
            if m + k > 0:
                count += 1
                word = digits >> (height - n)
                common = n - (value ^ word).bit_length()
                if common == n:
                    print("exact n,m,k", n, m, k)
                family = "both" if m and k else "three" if m else "five"
                best[family] = max(best.get(family, ()), (common, n, m, k))
            value *= 5
            k += 1
        three *= 3
        m += 1
    print("products", count)
    for family, row in sorted(best.items()):
        print(family, "best (bits,n,m,k)", row)


if __name__ == "__main__":
    main()
