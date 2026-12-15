#!/usr/bin/env python3
"""Exact finite checks for the prime-tail decoder, entropy and phase collisions.

Released under Apache 2.0 license as described in LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import islice, permutations
from math import factorial
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("check-gap-mean.py")))
D = 10**18
K = 20


@cache
def small_log(a, b):
    """Bounds for D log(a/b), b ≤ a ≤ 2b. The residual is less than one unit."""
    assert 0 < b <= a <= 2*b
    # log(a/b) = 2 atanh((a-b)/(a+b)), with argument in [0,1/3].
    assert 2*D*9 < 8*(2*K+1)*3**(2*K+1)
    lo = sum((2*D*(a-b)**j)//(j*(a+b)**j) for j in range(1, 2*K, 2))
    return lo, lo+K+1


@cache
def log_bounds(a, b=1):
    """Outward integer bounds for D log(a/b) when a ≥ b > 0."""
    assert a >= b > 0
    e = a.bit_length()-b.bit_length()
    e -= a < b << e
    return tuple(e*l+r for l, r in zip(small_log(2, 1), small_log(a, b << e)))


def rational_control(end):
    """On each dyadic shell G_i is even, at least four and O(log i).
    The resulting x_i = O(i log i) makes the tail recurrence telescope.
    A cycle has M, M-1, ..., 1 copies of 4, 6, ..., 2(M+1).
    """
    g = [0]
    while len(g) < end:
        n = len(g)
        lo, hi = log_bounds(n)
        m = max(1, 3*lo//(2*D))
        assert m == max(1, 3*hi//(2*D))
        row = [4+2*j for j in range(m) for _ in range(m-j)]
        g.extend(row*(n//len(row)) + [4]*(n%len(row)))
    # x_0 = 2, x_1 = 3, T_1 = 3 + G_1 = 7, hence S = (2+7)/2.
    x = [2, 3]
    tail = 7
    for i in range(1, end-1):
        gap = 2*g[i]-g[i+1]
        assert gap >= 2 and gap % 2 == 0
        x.append(x[-1]+gap)
        tail = 2*tail-x[i]
        assert tail == x[-1]+g[i+1]
    return x, g[:end]


def certified_integers(end):
    p = list(islice(helpers["primes_from"](2), end+224))
    scale = helpers["SCALE"]
    lo, hi = helpers["prime_tails"](p)
    y = [lo[i]//scale-p[i] for i in range(end)]
    assert all(y[i] == hi[i]//scale-p[i] for i in range(end))
    # Also check the common prefix directly against PrimeSeriesCertificate.lean.
    a, b = 9316329258278604653134747666625, 9316329258278604653134747843057
    prefix = 0
    for i in range(72):
        digit = a >> (101-i)
        assert digit == b >> (101-i) == prefix+p[i]+y[i]
        assert (digit % 2 == y[i] % 2) == (i != 1)
        prefix = 2*prefix+p[i]
    assert y[:6] == [1, 2, 2, 3, 2, 3]
    assert all(2*(y[i]-y[i+1]//2) == p[i+1]-p[i] for i in range(1, end-1))
    return p, y


def cost(counts):
    return tuple(sum(n*log_bounds(n)[j] for n in counts.values()) for j in (0, 1))


def entropy(y, n, k, t):
    """Return D times interval endpoints in nats and exact conditional collision."""
    classes = Counter(i % t for i in range(n, 2*n))
    pairs = Counter((i % t, tuple(y[i:i+k])) for i in range(n, 2*n))
    assert 2*n+k-1 <= len(y) and sum(pairs.values()) == sum(classes.values()) == n
    a, b = cost(classes)
    c, d = cost(pairs)
    col = sum(Fraction(v*v, classes[r]*n) for (r, _), v in pairs.items())
    return max(0, (a-d)//n), -((c-b)//n), col


def rounded_packets(stream, n):
    """Uses exactly the starting primes at n through 2*n-1+depth."""
    base = 1 << (n.bit_length()-1).bit_length()
    depth = 4*(base.bit_length()-1)
    assert 2*n+depth <= len(stream)
    modulus = base**4
    packet = helpers["packet"]
    value = packet(stream, n, depth)
    result = [None]*n
    for i in range(n, 2*n):
        if i in (n, n+1, n+n//2, 2*n-1):
            assert value == packet(stream, i, depth)
        result.append((value+base**3)//modulus)
        if i+1 < 2*n:
            value = (2*value - modulus*(stream[i+1]-stream[i])
                     + stream[i+depth+1]-stream[i+depth])
    return result, depth


def past_scores(stream, n, length, period):
    """Phase-conditioned collisions and minimum total rank with zero-based codes."""
    assert 0 < 2*length <= n
    bins = [Counter() for _ in range(period)]
    modulus = 1 << length
    s = helpers["packet"](stream, n-length, length) % modulus
    for i in range(n, 2*n):
        if i in (n, n+1, n+n//2, 2*n-1):
            assert s == helpers["packet"](stream, i-length, length) % modulus
        bins[i % period][s] += 1
        if i+1 < 2*n:
            s = (2*s + stream[i+1]-stream[i]) % modulus
    collision, rank = Fraction(), 0
    for counts in bins:
        a = sorted(counts.values(), reverse=True)
        if not a:
            continue
        collision += Fraction(sum(j*j for j in a), sum(a)*n)
        cost = sum(r*j for r, j in enumerate(a))
        # The cheapest code uses one rank per observed label in each phase.
        code = {label: j for j, (label, _) in enumerate(counts.most_common())}
        assert set(code.values()) == set(range(len(a)))
        assert sum(code[label]*v for label, v in counts.items()) == cost
        if len(a) <= 7:
            assert cost == min(sum(r*j for r, j in enumerate(p)) for p in permutations(a))
        assert 2*cost+sum(a) == sum(min(x, y) for x in a for y in a)
        rank += cost
    return collision, rank


def fixed(lo, hi):
    """Certify six decimals by rounding toward negative infinity."""
    assert lo <= hi
    q = int(lo*10**6//D)
    assert q == hi*10**6//D
    return f"{'-' if q < 0 else ''}{abs(q)//10**6}.{abs(q)%10**6:06d}"


def main():
    end = 2**19+20
    prime = certified_integers(end)
    model = rational_control(end)
    assert entropy([0, 1]*8, 8, 1, 1)[2] == Fraction(1, 2)
    assert entropy([0, 1]*8, 8, 1, 2)[2] == 1
    print("stream N k t T_N H_nats H/loglogN H-loglogN logN*collision")
    print("packets stream N T_N depth changed logN*packetCollision")
    print("past stream N T_N depth logN*pastCollision meanRank/logN")
    print("short stream N U_N depth logN*collision meanRank/logN")
    for n in (8, 32, 256, 4096, 65536, 262144):
        x, z = log_bounds(n)
        moving = factorial((n.bit_length()-1).bit_length()-1)
        a, b = log_bounds(x, D)[0], log_bounds(z, D)[1]
        for name, (stream, y) in (("prime", prime), ("rational", model)):
            collisions = {}
            for k, t in sorted({(1, 1), (1, 3), (1, 7), (1, moving), (2, 1)}):
                l, h, col = entropy(y, n, k, t)
                if k == 1:
                    assert all(c <= col for s, c in collisions.items() if t % s == 0)
                    collisions[t] = col
                print(name, n, k, t, moving, fixed(l, h),
                      fixed(Fraction(D*l, b), Fraction(D*h, a)),
                      fixed(l-b, h-a), fixed(col*x, col*z))
                if name == "rational" and k == 1:
                    total = sum(y[n:2*n])
                    # Exact unshifted finite inequality with positive scale x/D.
                    assert 16*x*n*D-8*total*D**2-16*n*D**2 <= 9*x*x*n*col
            m = (n.bit_length()-1).bit_length()
            for length in range(m, min(n//2, m+3)+1):
                c, r = past_scores(stream, n, length, moving)
                assert 16*x*n*D - 16*r*D**2 - 16*n*D**2 <= 9*x*x*n*c
                if name == "rational":
                    assert c >= collisions[moving]
                    assert 2*r <= sum(y[n:2*n])
                print("past", name, n, moving, length, fixed(c*x, c*z),
                      fixed(Fraction(r*D**2, n*z), Fraction(r*D**2, n*x)))
            slow = factorial((m-1).bit_length()-1)
            assert moving % slow == 0
            c, r = past_scores(stream, n, m+1, slow)
            fast_c, fast_r = past_scores(stream, n, m+1, moving)
            assert c <= fast_c and r >= fast_r
            assert 2*r <= n*((1 << m)-1)  # Even residues only.
            if name == "rational":
                assert 2*r <= sum(y[n:2*n])
            print("short", name, n, slow, m+1, fixed(c*x, c*z),
                  fixed(Fraction(r*D**2, n*z), Fraction(r*D**2, n*x)))
            rounded, depth = rounded_packets(stream, n)
            changed = sum(rounded[i] != y[i] for i in range(n, 2*n))
            col = entropy(rounded, n, 1, moving)[2]
            assert n*abs(col-collisions[moving]) <= 2*changed
            if name == "rational":
                assert changed == 0
            print("packets", name, n, moving, depth, changed, fixed(col*x, col*z))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks")
    main()
