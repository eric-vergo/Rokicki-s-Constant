#!/usr/bin/env python3
"""Check a weighted first-count test and signature variation with exact integers.

Released under Apache 2.0 license as described in LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""
from bisect import bisect_right
from fractions import Fraction
from itertools import islice
from math import sqrt
from pathlib import Path
from runpy import run_path

pred = run_path(str(Path(__file__).with_name("check-gap-prediction.py")))
helpers = pred["helpers"]
packet, classes, sparse_control = (pred[k] for k in ("packet", "classes", "sparse_control"))
SCALE = helpers["SCALE"]


def intensity(x, n, length, b, k, upper, rational):
    """Use scale span/n, at every anchor from n+L through 2n+L-1."""
    d, power = 1 << length, 1 << k
    start, end = n+length, 2*n+length
    span = x[end]-x[start]
    weight_unit = (power*b*span)**k
    horizon = ((power-2)*span)//(power*n)
    a = packet(x, n, length) % d
    mass = score = nonempty = 0
    for i in range(start, end):
        r = d-b*a % d
        weight = max(0, (power-2)*b*span-power*n*r)**k
        count = bisect_right(x, x[i]+horizon, i+1)-i-1
        assert i+1+count < len(x)
        if i in (start, start+1, (start+end)//2, end-1):
            direct = packet(x, i-length, length)
            assert a == direct % d
            test = Fraction(power-2, power)-Fraction(r*n, b*span)
            assert max(test, 0)**k == Fraction(weight, weight_unit)
            assert count == sum(x[j] <= x[i]+horizon
                                for j in range(i+1, min(len(x), i+horizon+1)))
        mass += weight
        score += weight*count
        nonempty += weight*(count > 0)
        a = (2*a+x[i+1]-x[i]) % d
    correction = weight_unit*(SCALE*d+b*upper)
    excluded = (mass*(power-1)-power*score)*SCALE*d > power*correction
    if rational:
        assert not excluded
        assert (mass*(power-1)-power*nonempty)*SCALE*d <= power*correction
    ratio = "empty" if not mass else f"{nonempty/mass:.6f} {score/mass:.6f}"
    return f"{mass/(n*weight_unit):.8g} {ratio} {int(excluded)}"


def variation(x, n, length, upper, rational):
    start, end = n+length, 2*n+length
    span = x[end]-x[start]
    groups = classes(x, n, length)
    counts = [(len(g), sum(n*(x[i+1]-x[i]) > 3*span for i in g)) for g in groups]
    hits = sum(h for _, h in counts)
    if not hits:
        return "no hits"
    errors = [n*h-hits*s for s, h in counts]
    assert sum(errors) == 0
    tv = Fraction(sum(map(abs, errors)), 2*hits*n)
    assert tv == Fraction(sum(max(e, 0) for e in errors), hits*n)
    overlap = sum(min(hits*s, n*h) for s, h in counts)
    assert Fraction(overlap, n) == hits*(1-tv)
    d = 1 << length
    # Actual odd primes give only even signatures. The rational control can give both parities.
    modulus = d if rational else d//2
    if not rational:
        assert all(packet(x, g[0]-length, length) % 2 == 0 for g in groups)
    fourier = Fraction(modulus*sum(e*e for e in errors), (2*hits*n)**2)
    assert tv*tv <= fourier
    lhs = hits*(1-tv)
    budget = Fraction(upper, SCALE)
    cutoff = 0
    if lhs > Fraction(2*hits, 3*span)*budget:
        bound = lhs*d/budget
        cutoff = (bound.numerator-1)//bound.denominator
        assert cutoff < bound <= cutoff+1
    if rational:
        assert cutoff == 0
    return f"{hits} {float(tv):.6f} {sqrt(fourier):.6f} {cutoff}"


def check_small(p):
    # N=8, x=8, k=L=3. Only i=12,14 have positive weight, both 1/8.
    terms = []
    for i in range(8, 16):
        a = sum(2**(2-j)*(p[i+j+1]-p[i+j]) for j in range(3))
        assert a == packet(p, i, 3)
        w = max(0, Fraction(6-(8-a%8), 8))**3
        if w:
            terms.append((i, p[i+3], w, [q for q in p if p[i+3] < q <= p[i+3]+6]))
    assert terms == [(12, 53, Fraction(1, 8), [59]), (14, 61, Fraction(1, 8), [67])]
    print("Endpoint check: two weights of 1/8, both next primes exactly six units away.")


def main():
    p = list(islice(helpers["primes_from"](2), 2*(1 << 18)+432))
    check_small(p)
    x = sparse_control(p)
    lo, hi = helpers["prime_tails"](p)
    tails = [4]
    for a in x:
        tails.append(2*tails[-1]-a)
    print("variation stream N L hits TV Fourier_bound cutoff")
    print("weights stream N L b k mean_weight nonempty_ratio count_ratio exclusion")
    for e in (12, 16, 18):
        n = 1 << e
        length = 2*(e-1).bit_length()+2
        start, end = n+length, 2*n+length
        for name, stream, upper in (("primes", p, hi[end]-lo[start]),
                                    ("sparse", x, SCALE*(tails[end]-tails[start]))):
            control = name == "sparse"
            print("variation", name, n, length, variation(stream, n, length, upper, control))
            for b in (1, 3, 7):
                for k in (3, 5, 8):
                    print("weights", name, n, length, b, k,
                          intensity(stream, n, length, b, k, upper, control))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks")
    main()
