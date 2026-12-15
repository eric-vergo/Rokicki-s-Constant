#!/usr/bin/env python3
"""Exact second moments for short signatures, including repeated indices.

Released under Apache 2.0 license as described in LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
"""
from collections import Counter
from fractions import Fraction
from itertools import islice
from math import factorial
from pathlib import Path
from runpy import run_path

env = run_path(str(Path(__file__).with_name("check-gap-entropy.py")))
D = env["D"]
helpers = env["helpers"]


def labels(stream, n):
    length = (n.bit_length()-1).bit_length()+1
    d = 1 << length
    s = helpers["packet"](stream, n-length, length) % d
    out = []
    for i in range(n, 2*n):
        if i == n or i == 2*n-1 or i % 1024 == 0:
            assert s == sum((stream[i-j]-stream[i-j-1]) << j for j in range(length)) % d
        out.append(s)
        if i+1 < 2*n:
            s = (2*s + stream[i+1]-stream[i]) % d
    return out


def scaled(q, k, x, z):
    """Return certified floor to six decimals of q*(1.4 log n)^k."""
    lo = q * Fraction(7*x, 5*D)**k
    hi = q * Fraction(7*z, 5*D)**k
    return env["fixed"](lo*D, hi*D)


def census(s, n, t, stride, k):
    end = n-stride*(k-1)
    hist = Counter((i % t, tuple(s[i:i+k*stride:stride])) for i in range(end))
    assert sum(hist.values()) == end
    if n <= 256:
        pairs = sum(all(s[i+j*stride] == s[u+j*stride] for j in range(k))
                    for i in range(end) for u in range(i % t, end, t))
        assert pairs == sum(v*v for v in hist.values())
    counts = Counter()
    for (_, word), v in hist.items():
        counts[word] += v
    raw = sum(v*v for v in counts.values())
    tagged = t * sum(v*v for v in hist.values())
    assert raw <= tagged <= t*raw
    return end, raw, tagged


def main():
    end = 2**19
    primes = list(islice(helpers["primes_from"](2), end))
    control, _ = env["rational_control"](end)
    print("stream N U stride k starts scaledRaw scaledTagged scaledTaggedSelf")
    for n in (8, 256, 4096, 65536, 262144):
        x, z = env["log_bounds"](n)
        t = factorial(((n.bit_length()-1).bit_length()-1).bit_length()-1)
        for name, stream in (("prime", primes), ("control", control)):
            s = labels(stream, n)
            if name == "prime" and n == 8:
                assert s == [0, 6, 6, 2, 0, 2, 0, 6]
            for stride in (1, 2):
                for k in (2, 3, 4):
                    size, raw, tagged = census(s, n, t, stride, k)
                    print(name, n, t, stride, k, size,
                          *(scaled(Fraction(v, n*n), k, x, z)
                            for v in (raw, tagged, t*size)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks")
    main()
