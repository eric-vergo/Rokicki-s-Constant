#!/usr/bin/env python3
"""Finite two-gap diagnostics. All displayed ratios are rounded down.

Released under Apache 2.0 license as described in LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import islice
from pathlib import Path
from runpy import run_path

env = run_path(str(Path(__file__).with_name("check-gap-entropy.py")))
D, helpers = env["D"], env["helpers"]
SCALE = 10**18


@cache
def reciprocal(value, n):
    """Outward bounds for SCALE/q(value) at x=log n."""
    assert value >= 6 and value % 2 == 0
    j, b = divmod((value - 6) // 2, 2)
    lo, hi = env["log_bounds"](n)
    a, z = 1 - Fraction(2*D, lo), 1 - Fraction(2*D, hi)
    qlo = (1-z)*a**(j+b)*(1-z**(j+1))
    qhi = (1-a)*z**(j+b)*(1-a**(j+1))
    assert 0 < qlo <= qhi
    return SCALE // qhi, -(-SCALE // qlo)


def examine(stream, n, depth, cap_factor):
    """Three stride-two letters. Every step uses the same retained starts."""
    d = 1 << depth
    start, end = n-2, 2*n
    labels = [helpers["packet"](stream, start-depth, depth) % d]
    for i in range(start+1, end):
        labels.append((2*labels[-1] + stream[i] - stream[i-1]) % d)
    values = [stream[i+1] + stream[i+2] - 2*stream[i] for i in range(start, end-2)]
    assert all(labels[j+2] == (4*labels[j]+v) % d for j, v in enumerate(values))
    lo, hi = env["log_bounds"](n)
    cap = (cap_factor*lo) // D if cap_factor else max(values)
    if cap_factor:
        assert cap == (cap_factor*hi) // D
    keep = [i for i in range(n-4) if max(values[i:i+5:2]) <= cap]
    out = [len(keep)]
    for j in range(3):
        rows = Counter((tuple(labels[i+2:i+2*j+2:2]) if j else labels[i],
                        values[i+2*j]) for i in keep)
        counts = Counter()
        for (hist, _), size in rows.items():
            counts[hist] += size
        low = high = 0
        for (hist, value), size in rows.items():
            u = counts[hist]
            # At j=0, the prefix is empty and the conditioning label precedes it.
            m = u if j else len(keep)
            a, z = reciprocal(value, n)
            low += a*size**2*m // u
            high += -(-z*size**2*m // u)
        den = sum(v*v for v in counts.values()) if j else len(keep)**2
        result = low*10**6 // (den*SCALE)
        assert result == high*10**6 // (den*SCALE)
        out.append(result)
    return out


def main():
    for p in (3, 5, 7, 11):
        for a in range(1, p):
            # A model check with fixed current unit and two fresh future units.
            hist = Counter((b+c-2*a) % p for b in range(1, p) for c in range(1, p))
            assert hist[(-2*a) % p] == p-1
            cost = Fraction(p*sum(v*v for v in hist.values()), (p-1)**4)
            assert cost == 1 + Fraction(1, (p-1)**3)
    primes = list(islice(helpers["primes_from"](2), 2**19))
    control, _ = env["rational_control"](2**19)
    print("stream N L cap/logN(0=none) retained  budget0 budget1 budget2")
    for n in (2**14, 2**18):
        for name, seq in (("prime", primes), ("rational", control)):
            for cap in (0, 12, 8):
                size, *costs = examine(seq, n, 7, cap)
                if (name, n, cap) == ("prime", 2**18, 12):
                    assert [size, *costs] == [256800, 1296892, 1297386, 2171364]
                print(name, n, 7, cap, size,
                      *(f"{v//10**6}.{v%10**6:06d}" for v in costs))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks")
    main()
