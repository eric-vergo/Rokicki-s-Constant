#!/usr/bin/env python3
"""Exact marked binomial moments for increasing selections of odd primes.

Start at p < cutoff and include all successors q <= p + width. A selection
for an L-bit word includes p, L-2 interior primes and its last prime q.
Group selections by d, the number of unselected primes strictly inside.
The integer excess is 2^L times marked selections minus all selections.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

import argparse
import importlib.util
import json
import math
import sys
from pathlib import Path


def prime_stream():
    sys.dont_write_bytecode = True
    source = Path(__file__).resolve().with_name("consecutive_primes.py")
    spec = importlib.util.spec_from_file_location("_rokicki_primes", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.primes_from


def moments(cutoff, width, word):
    primes = list(prime_stream()(3, cutoff + width))
    length = len(word)
    r = length - 2
    hits, totals = [0], [0]
    n = 0
    for m, p in enumerate(primes):
        if p >= cutoff:
            break
        n += 1
        # dp[i] counts ways to have selected the start and i interior positions.
        dp = [int((p >> 1) & 1 == word[0])] + [0] * r
        for end in range(m + 1, len(primes)):
            if primes[end] > p + width:
                break
            bit = (primes[end] >> 1) & 1
            d = end - m - 1 - r
            if d >= 0:
                if d == len(hits):
                    hits.append(0)
                    totals.append(0)
                totals[d] += math.comb(r + d, r)
                if bit == word[-1]:
                    hits[d] += dp[r]
            for i in range(r, 0, -1):
                if bit == word[i]:
                    dp[i] += dp[i - 1]
    signed = [(1 << length) * a - b for a, b in zip(hits, totals)]
    transform = [sum(math.comb(d, k) * signed[d] for d in range(k, len(signed)))
                 for k in range(len(signed))]
    recovered = sum(transform[::2]) - sum(transform[1::2])
    assert recovered == signed[0]
    return dict(starts=n, width=width, cutoff=cutoff, word="".join(map(str, word)),
                marked=hits, unmarked=totals, excess=signed, binomial=transform,
                recovered=recovered, denominator=(1 << length) * n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", required=True, type=int)
    parser.add_argument("--width", required=True, type=int)
    parser.add_argument("--word", required=True)
    args = parser.parse_args()
    if args.cutoff <= 3 or args.width < 0:
        parser.error("cutoff must exceed 3 and width must be nonnegative")
    if len(args.word) < 2 or set(args.word) - set("01"):
        parser.error("provide at least two binary digits")
    print(json.dumps(moments(args.cutoff, args.width, list(map(int, args.word)))))


if __name__ == "__main__":
    main()
