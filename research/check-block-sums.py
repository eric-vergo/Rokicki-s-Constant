#!/usr/bin/env python3
"""Find equal pair sums of distinct prime blocks with no equal or complementary words."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

from itertools import combinations, islice
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from consecutive_primes import primes_from


def blocks(bits, n, length):
    return [int(bits[i:i + length], 2) for i in range(n)]


def separated(words, length):
    mask = (1 << length) - 1
    seen = set(words)
    return len(seen) == len(words) and all(mask - x not in seen for x in words)


def collision(words):
    """With distinct words, different pairs of equal sum cannot share an index."""
    seen = {}
    for i, x in enumerate(words):
        for j in range(i):
            total = x + words[j]
            if total in seen:
                return seen[total] + (j, i)
            seen[total] = (j, i)
    return None


def check_small(bits):
    for n in range(4, 17):
        for length in range(2, 19):
            words = blocks(bits, n, length)
            if separated(words, length):
                sums = [sum(p) for p in combinations(words, 2)]
                assert bool(collision(words)) == (len(set(sums)) < len(sums))


def certify_upper_bound(words):
    # Beyond this prefix equality forces coarse pair sums to differ by <2.
    coarse = sorted(x + y for x, y in combinations(words, 2))
    assert all(y - x >= 2 for x, y in zip(coarse, coarse[1:]))


def main():
    width = 64
    limit = 1024
    bits = "".join(str(int(p % 4 == 3))
                   for p in islice(primes_from(3, segment=65536), limit - 1 + width))
    assert len(bits) == limit - 1 + width
    check_small(bits)
    certify_upper_bound(blocks(bits, limit, width))
    print("prefix bits, guard", len(bits), width - 1)
    for j in range(4, 11):
        n = 1 << j
        for length in range(width - 1, 0, -1):
            words = blocks(bits, n, length)
            if not separated(words, length):
                print(n, "none")
                break
            hit = collision(words)
            if hit:
                a, b, c, d = hit
                assert len(set(hit)) == 4
                assert words[a] + words[b] == words[c] + words[d]
                print(n, length, hit, tuple(words[i] for i in hit))
                break


if __name__ == "__main__":
    main()
