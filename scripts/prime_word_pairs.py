#!/usr/bin/env python3
"""Exact pair counts for odd-prime words, with optional deletion by multiplicity.

Read K-1 successor primes beyond the final start. A lag h counts only pairs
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sample = parser.add_mutually_exclusive_group(required=True)
    sample.add_argument("--primes", type=int, help="number of odd-prime starts")
    sample.add_argument("--cutoff", type=int, help="strict upper bound on starting prime")
    parser.add_argument("--length", type=int, required=True)
    parser.add_argument("--threshold", type=int, help="drop words occurring more often")
    parser.add_argument("--lag", type=int, action="append", default=[])
    args = parser.parse_args()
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
    print(json.dumps(dict(last_start_prime=last, **result), sort_keys=True))


if __name__ == "__main__":
    main()
