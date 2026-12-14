#!/usr/bin/env python3
"""Exact pair counts for odd-prime words, with optional deletion by multiplicity.

Read K-1 successor primes beyond the final start, or 2K with --strips.
Strip comparisons keep only starts whose next 2K successors fit in height K³,
and require starting-prime separation strictly above K³. A majority code keeps
the initial bit, a pair of equal bits from each following triple, and the
unaltered suffix. It witnesses some of the allowed matches after deletions.
A lag h counts only pairs
(m, m+h). The pair totals count both orders and include self-pairs unless
labelled disjoint. Dropping a start never splices its digits out of the stream.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

import argparse
import importlib.util
import itertools
import json
import sys
from collections import Counter
from pathlib import Path


def load_digits():
    sys.dont_write_bytecode = True
    path = Path(__file__).resolve().with_name("error_discrepancy.py")
    spec = importlib.util.spec_from_file_location("_rokicki_digits", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_words(digits, sample, length):
    inside, beyond = sample.streams()
    mask = (1 << length) - 1
    words = []
    word = 0
    last = None
    n = 0
    for n, prime in enumerate(inside, 1):
        word = ((word << 1) | digits.digit(prime)) & mask
        last = prime
        if n >= length:
            words.append(word)
    if last is None:
        raise ValueError("the sample has no odd primes")
    for i, prime in enumerate(itertools.islice(beyond, length - 1), n + 1):
        word = ((word << 1) | digits.digit(prime)) & mask
        if i >= length:
            words.append(word)
    assert len(words) == n
    return words, last


def pairs(words, length, threshold, lags):
    counts = Counter(words)
    removed = {w for w, c in counts.items() if threshold is not None and c > threshold}
    retained = sum(c for w, c in counts.items() if w not in removed)
    total = sum(c * c for w, c in counts.items() if w not in removed)
    # At m, recent holds words at earlier starts at distance strictly below K.
    recent = Counter()
    overlap = 0
    for m, word in enumerate(words):
        if m >= length:
            old = words[m - length]
            recent[old] -= 1
            if not recent[old]:
                del recent[old]
        if word not in removed:
            overlap += recent[word]
        recent[word] += 1
    by_lag = {
        h: sum(words[m] == words[m + h] and words[m] not in removed
               for m in range(len(words) - h))
        for h in lags
    }
    return dict(starts=len(words), length=length, threshold=threshold,
                discarded_types=len(removed), retained_starts=retained,
                retained_pairs=total, intersecting_pairs=retained + 2 * overlap,
                disjoint_pairs=total - retained - 2 * overlap, positive_lags=by_lag)


def strips(digits, words, length, threshold, skips):
    primes = list(itertools.islice(digits.primes_from(3), len(words) + 2 * length))
    bits = bytearray(map(digits.digit, primes))
    width = length ** 3
    counts = Counter(words)
    starts = [m for m, w in enumerate(words)
              if (threshold is None or counts[w] <= threshold)
              and primes[m + 2 * length] <= primes[m] + width]

    def code(m, t):
        key = bits[m]
        for i in range(m + 1, m + 1 + 3 * t, 3):
            key = 2 * key + (bits[i] + bits[i+1] + bits[i+2] >= 2)
        for i in range(m + 1 + 3 * t, m + length + t):
            key = 2 * key + bits[i]
        return key

    def separated(key):
        # Previously seen starts join the histogram once strictly separated.
        seen = Counter()
        left = matches = 0
        for m in starts:
            while primes[starts[left]] + width < primes[m]:
                seen[key(starts[left])] += 1
                left += 1
            matches += seen[key(m)]
        return 2 * matches

    return dict(width=width, short_retained=len(starts),
                disjoint=separated(lambda m: 0), exact=separated(words.__getitem__),
                majority={t: separated(lambda m: code(m, t)) for t in skips})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sample = parser.add_mutually_exclusive_group(required=True)
    sample.add_argument("--primes", type=int, help="number of odd-prime starts")
    sample.add_argument("--cutoff", type=int, help="strict upper bound on starting prime")
    parser.add_argument("--length", type=int, required=True)
    parser.add_argument("--threshold", type=int, help="drop words occurring more often")
    parser.add_argument("--lag", type=int, action="append", default=[])
    parser.add_argument("--strips", action="store_true", help="compare short height strips")
    parser.add_argument("--majority", type=int, action="append", default=[],
                        help="skips per strip in the majority construction")
    args = parser.parse_args()
    if any(t < 0 or 2 * t + 1 > args.length for t in args.majority):
        parser.error("majority skip count must satisfy 0 <= 2t < length")
    if args.length < 1 or any(h < 1 for h in args.lag):
        parser.error("length and lags must be positive")
    if args.threshold is not None and args.threshold < 0:
        parser.error("threshold must be nonnegative")
    if (args.primes is not None and args.primes < 1) or (
            args.cutoff is not None and args.cutoff <= 3):
        parser.error("the sample needs at least one odd prime")
    digits = load_digits()
    sample = digits.Sample(cutoff=args.cutoff, primes=args.primes)
    words, last = read_words(digits, sample, args.length)
    result = pairs(words, args.length, args.threshold, args.lag)
    if args.strips or args.majority:
        result["strips"] = strips(digits, words, args.length, args.threshold, args.majority)
    print(json.dumps(dict(last_start_prime=last, **result), sort_keys=True))


if __name__ == "__main__":
    main()
