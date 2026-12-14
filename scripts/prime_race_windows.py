#!/usr/bin/env python3
"""Finite second moment of the modulo-four prime race in short windows.

Use odd primes p < cutoff, with zero extension outside their support.
Include every integer translate of (x, x+width] meeting the support.
The signed pair totals count only p < q. Integer arithmetic throughout.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

import argparse
import importlib.util
import json
import math
import sys
from pathlib import Path


def odd_primes(cutoff):
    sys.dont_write_bytecode = True
    source = Path(__file__).resolve().with_name("consecutive_primes.py")
    spec = importlib.util.spec_from_file_location("_rokicki_primes", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return list(module.primes_from(3, cutoff))


def census(primes, width, order):
    # At x=p-width add the prime p. At x=p remove it.
    left = right = lead = energy = 0
    n = len(primes)
    prev = primes[0] - width
    while left < n:
        enter = right < n and primes[right] - width < primes[left]
        x = primes[right] - width if enter else primes[left]
        energy += (x - prev) * lead**2
        prev = x
        if enter:
            lead += 2 - primes[right] % 4
            right += 1
        else:
            lead -= 2 - primes[left] % 4
            left += 1

    weighted = [0] * (order + 1)
    raw = consecutive = 0
    for i, p in enumerate(primes):
        for j in range(i + 1, n):
            gap = primes[j] - p
            if gap > width:
                break
            sign = 1 if gap % 4 == 0 else -1
            raw += sign
            extras = j - i - 1
            value = (width - gap) * sign
            if extras == 0:
                consecutive += value
            for k in range(min(order, extras) + 1):
                weighted[k] += math.comb(extras, k) * value
    assert energy == width * n + 2 * weighted[0]
    return dict(width=width, primes=n, energy=energy, diagonal=width*n,
                rectangular=raw, triangular=weighted, consecutive=consecutive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, required=True)
    parser.add_argument("--width", type=int, action="append", required=True)
    parser.add_argument("--order", type=int, default=0)
    args = parser.parse_args()
    if args.cutoff <= 3 or min(args.width) <= 0 or args.order < 0:
        parser.error("need cutoff above 3, positive widths and nonnegative order")
    primes = odd_primes(args.cutoff)
    print(json.dumps([census(primes, h, args.order) for h in args.width]))


if __name__ == "__main__":
    main()
