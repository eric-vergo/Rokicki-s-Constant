#!/usr/bin/env python3
"""Certified information per letter, in nats above the raw Shannon threshold.

Released under Apache 2.0 license as described in LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
"""
from collections import Counter
from fractions import Fraction
from itertools import islice
from pathlib import Path
from runpy import run_path

env = run_path(str(Path(__file__).with_name("check-gap-entropy.py")))
D, helpers, logs = env["D"], env["helpers"], env["log_bounds"]


def entropy(counts, size):
    """Bounds on D times empirical Shannon entropy."""
    assert sum(counts.values()) == size
    terms = [sum(v*logs(v)[s] for v in counts.values()) for s in range(2)]
    return tuple(logs(size)[s]-Fraction(terms[1-s], size) for s in range(2))


def excess(info, level, k):
    """Outward intervals must agree after rounding down to six decimals."""
    low, high = (int((Fraction(info[s], k)-level[1-s])*10**6 // D) for s in range(2))
    assert low == high
    return low


def evaluate(values, n, depth, k):
    # First entry precedes the word by two positions.
    d = 1 << depth
    first = n-2
    labels = [helpers["packet"](values, first-depth, depth) % d]
    for i in range(first+1, 2*n):
        labels.append((2*labels[-1]+values[i]-values[i-1]) % d)
    m = n-2*(k-1)
    joint, raw, prior, unfolded = Counter(), Counter(), Counter(), Counter()
    for i in range(m):
        start = first+i
        prev = labels[i]
        word = tuple(labels[i+2:i+2*k+2:2])
        # k signatures cover k-1 exact pairs on the very same m starts.
        pairs = tuple(values[p+1]+values[p+2]-2*values[p]
                      for p in range(start+2, start+2*k, 2))
        unfolded[pairs] += 1
        joint[prev, word] += 1
        raw[word] += 1
        prior[prev] += 1
        if i % 4096 == 0 or i == m-1:
            for j, letter in enumerate(word):
                p = start+2*j
                y = values[p+1]+values[p+2]-2*values[p]
                assert letter == (4*prev+y) % d
                assert letter == helpers["packet"](values, p+2-depth, depth) % d
                prev = letter
    # Given the prior, replacing each letter by the two-gap innovation mod d
    # is bijective by the recurrence just checked.
    full, initial = entropy(joint, m), entropy(prior, m)
    conditional = tuple(full[s]-initial[1-s] for s in range(2))
    second = logs(m*m, sum(v*v for v in raw.values()))
    level = tuple(D+logs(n*logs(n)[s], 2*m*D)[s] for s in range(2))
    return tuple(excess(cost, level, k) for cost in (entropy(raw, m), conditional, second, entropy(unfolded, m)))


def decimal(v):
    return ("-" if v < 0 else "") + f"{abs(v)//10**6}.{abs(v)%10**6:06d}"


def main():
    primes = list(islice(helpers["primes_from"](2), 2**19))
    control, _ = env["rational_control"](2**19)
    print("stream N L letters pairs raw conditional collision unfolded")
    for n, depth in ((65536, 5), (262144, 6), (262144, 7)):
        for name, stream in (("prime", primes), ("rational", control)):
            for k in (1, 2, 3, 4):
                scores = evaluate(stream, n, depth, k)
                if name == "prime" and n == 65536 and k == 3:
                    assert scores[0] > 0 > scores[2]
                print(name, n, depth, k, k-1, *map(decimal, scores))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks")
    main()
