#!/usr/bin/env python3
"""Predict future weighted gaps from preceding residues, including rational controls.

Released under Apache 2.0 license as described in LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import islice, permutations
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("check-gap-mean.py")))
SCALE = helpers["SCALE"]
packet = helpers["packet"]


def sparse_control(primes):
    """Compress the binary digits of 4-S, changing only chunk ends.

    At each chunk start i choose maximal t up to floor(log2 log2 i)
    with outgoing gap at least 2^t at its final entry. Length 1 works
    after p_0. The prefix bits use certified prime-tail enclosures.
    """
    lo, hi = helpers["prime_tails"](primes)
    assert 7*SCALE < 2*lo[0] <= 2*hi[0] < 8*SCALE
    x = [2]
    t_x = 6  # T_1(x) = 2*4 - 2
    while len(x) < len(primes) - 224:
        i = len(x)
        length = max(1, (i.bit_length()-1).bit_length()-1)
        while primes[i+length] - primes[i+length-1] < (1 << length):
            length -= 1
        assert length > 0
        lift = 0
        for j in range(i, i+length):
            # Bit j of 4-S uses the fractional part of -T_j(primes).
            bit = (-2*hi[j] // SCALE) % 2
            assert -2*hi[j] // SCALE == -2*lo[j] // SCALE
            lift = 2*lift + bit
            x.append(primes[j] + (lift if j+1 == i+length else 0))
            assert x[-2] < x[-1] < primes[j+1]
            t_x = 2*t_x - x[-1]
        # The remaining correction is exactly the next uncompressed suffix.
        assert 0 < t_x*SCALE-hi[len(x)] <= t_x*SCALE-lo[len(x)] < SCALE
    return x


def losses(values):
    """Median cost, worst permutation cost and uniform independent pair cost."""
    a = sorted(values)
    m = len(a)
    median = sum(abs(t-a[m//2]) for t in a)
    reverse = sum(abs(t-s) for t, s in zip(a, reversed(a)))
    independent = 2*sum((2*i+1-m)*t for i, t in enumerate(a))
    assert reverse == 2*median
    return median, reverse, Fraction(independent, m)


def best_mass(values, capacity):
    """Largest sum from assigning n visits to n targets, capacity per target."""
    a = sorted(values, reverse=True)
    q, r = divmod(len(a), capacity)
    return capacity * sum(a[:q]) + (r*a[q] if r else 0)


def quantile_loss(values, weight):
    rank = weight*len(values)//(weight+1)
    t = sorted(values)[rank]
    return sum(max(t-v, weight*(v-t)) for v in values)


def check_losses():
    for a in ([2], [1, 1, 7], [3, 7, 6, 1], [4, 0, 3, 1, 4]):
        for capacity in (1, 2, 4, 8, 16):
            assert best_mass(a, capacity) == sum(a)+quantile_loss(a, capacity-1)
        median, reverse, independent = losses(a)
        assert median == min(sum(abs(t-s) for t in a) for s in a)
        assert reverse == max(sum(abs(t-s) for t, s in zip(a, b)) for b in permutations(a))
        assert independent == Fraction(sum(abs(t-s) for t in a for s in a), len(a))


def classes(x, n, length):
    """Key by the residue of the packet ending at i. Gap i is the first unknown."""
    d = 1 << length
    a = packet(x, n, length) % d
    groups = defaultdict(list)
    for i in range(n+length, 2*n+length):
        if i in (n+length, n+length+1, 2*n+length-1):
            assert a == packet(x, i-length, length) % d
        groups[a].append(i)
        a = (2*a + x[i+1]-x[i]) % d
    return list(groups.values())


def passes(a, b, scale, bound):
    """Both inner and outer inequalities allow equality for (lo, hi] tails."""
    assert a[0] < a[1] and b[0] < b[1]
    return a[1] <= b[0] and bound*(b[1]-a[0]) <= scale


def check_endpoints(p):
    assert passes((1, 2), (2, 5), 8, 2)
    assert not passes((1, 3), (2, 5), 8, 2)
    assert not passes((1, 2), (2, 5), 8, 3)
    assert not passes((2, 5), (1, 2), 8, 2)

    def direct(i, k):
        return sum(Fraction(p[i+t+1]-p[i+t], 2**(t+1)) for t in range(k))

    assert [direct(i, 4)*16 for i in [11, 13]] == [54, 70]
    endpoints = []
    for i in (15, 17):
        lower = direct(i, 17) * 2**17
        u = i+17
        endpoints.append((lower, lower+16*((u+5)**2+2)))
    assert endpoints == [(620422, 642358), (646694, 671062)]
    assert passes(*endpoints, 2**21, 41)
    assert not passes(*endpoints, 2**21, 42)
    assert pair_check(p, [[15, 17]], 8, 4, 17, 1) == (11, 13, 50640, 41)
    print("Endpoint checks passed, starts 11 and 13 exclude through 41.")


def pair_check(x, groups, n, length, depth, factor):
    # Numerators for the forward intervals, relative to each terminal index.
    values = {}
    a = packet(x, n+length, depth)
    for i in range(n+length, 2*n+length):
        u = i+depth
        values[i] = (a, a+factor*16*((u+4)**2+2*(u+4)+3))
        a = 2*a - ((x[i+1]-x[i]) << depth) + x[u+1]-x[u]
    best = None
    for g in groups:
        # Scan neighboring lower endpoints only. No optimality is claimed.
        order = sorted(g, key=values.get)
        for i, j in zip(order, order[1:]):
            lo, hi = values[i]
            low, high = values[j]
            if hi <= low and (best is None or high-lo < best[0]):
                best = (high-lo, i, j)
    if best is None:
        return None
    width, i, j = best
    b = (1 << (length+depth))//width
    assert packet(x, i-length, length) % (1 << length) == packet(x, j-length, length) % (1 << length)
    assert packet(x, i, depth) == values[i][0] and packet(x, j, depth) == values[j][0]
    assert passes(values[i], values[j], 1 << (length+depth), b)
    assert not passes(values[i], values[j], 1 << (length+depth), b+1)
    assert b*width <= 1 << (length+depth) < (b+1)*width
    return i-length, j-length, width, b


def class_costs(gaps, d):
    """Each pair (a,b) contributes a*B+b in units of 1/(2B)."""
    counts = Counter(gaps)
    n = len(gaps)
    left = n
    costs = [(0, 2*d*n)]
    for g in sorted(counts):
        left -= counts[g]
        costs.append((n*g, 2*d*left))
    return costs


def threshold_check(x, groups, d, tail_cap):
    costs = [class_costs([x[i+1]-x[i] for i in g], d) for g in groups]

    def excluded(b):
        total = sum(min(u*b+v for u, v in row) for row in costs)
        return total*SCALE > 2*b*tail_cap

    lo, hi = 0, 1
    while excluded(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (hi+lo)//2
        if excluded(mid):
            lo = mid
        else:
            hi = mid
    assert not lo or excluded(lo)
    assert not excluded(lo+1)
    return lo


def check_thresholds():
    # Compare integer minimization with an exhaustive price search in half-gap units.
    for gaps in ([8], [2, 6, 4, 2], [2, 8, 42, 8, 2], [2, 4, 10, 20, 80]):
        for b in (1, 2, 7, 9, 33):
            for d in (2, 8, 64):
                target = min(u*b+v for u, v in class_costs(gaps, d))
                score = min(sum(Fraction(t, 2) + (Fraction(d, b) if g > t else 0)
                                for g in gaps) for t in range(max(gaps)+1))
                assert target == 2*b*score
    print("Threshold checks passed, including repeated and oversized values.")


def sample(label, x, n, length, tail_cap=None):
    groups = classes(x, n, length)
    span = x[2*n+length] - x[n+length]
    # Estimate log N by the exact shell mean span/N. Cap forecasts at twice that mean.
    hot = sum(len(g) for g in groups if
              100*sum(n*(x[i+1]-x[i]) >= 3*span for i in g) >= len(g))
    print(label, n, length, len(groups), hot, end="")
    cutoffs = []
    sharp = []
    for capacity in (4, 8, 16):
        total = bounded = 0
        for g in groups:
            raw = [n*(x[i+1]-x[i]) for i in g]
            capped = [min(r, 4*span) for r in raw]
            finite = [r if r <= 4*span else 0 for r in raw]
            score = best_mass(capped, capacity)
            assert score == sum(capped) + quantile_loss(capped, capacity-1)
            total += score
            bounded += best_mass(finite, capacity)
        if tail_cap:
            # total/(2N) > U(1 + K * (2 span / N) * b / D), U = tail_cap/SCALE.
            top = (total*SCALE-2*n*tail_cap) * (1 << length)
            bottom = 4*capacity*span*tail_cap
            b = max(0, (top-1)//bottom)
            score = Fraction(total, 2*n)
            upper = Fraction(tail_cap, SCALE)
            fee = Fraction(2*capacity*span, n*(1 << length))
            assert not b or score > upper*(1+fee*b)
            assert score <= upper*(1+fee*(b+1))
            cutoffs.append(b)
            cutoff = n*(1 << length)//(2*capacity*span) if score > upper else 0
            assert b <= cutoff
            sharp.append(cutoff)
        print(f" {total/(2*n*span):.5f}/{bounded/(2*n*span):.5f}", end="")
    for k in (1, 2, 3, 4, 6):
        median = 0
        independent = Fraction()
        for g in groups:
            v = [min(n*packet(x, i, k), 2*span*(1 << k)) for i in g]
            m, _, p = losses(v)
            median += m
            independent += p
        # Ratios to the rationality thresholds 2^-k and 2^(1-k).
        print(f" {median/(n*span):.5f}/{float(independent/(2*n*span)):.5f}", end="")
    print()
    if cutoffs:
        threshold = threshold_check(x, groups, 1 << length, tail_cap)
        assert max(sharp) <= threshold
        if label == "sparse":
            assert threshold == 0
        print("cutoffs fee", *cutoffs, "sharp", *sharp, "threshold", threshold)
    if label != "period":
        for offset in (0, 6, 10, 44):
            depth = 2*(n.bit_length()-1)+offset
            pair = pair_check(x, groups, n, length, depth, 1 if label == "primes" else 2)
            if label == "sparse":
                assert pair is None or pair[-1] == 0
            print("pair", depth, pair)


def main():
    check_losses()
    check_thresholds()
    p = list(islice(helpers["primes_from"](2), 2*(1 << 18)+432))
    check_endpoints(p)
    x = sparse_control(p)
    control = [4]
    for a in x:
        control.append(2*control[-1]-a)
        assert control[-1] > a
    lo, hi = helpers["prime_tails"](p)
    period = [2]
    for i in range(2*(1 << 12)+128):
        period.append(period[-1] + (2 if i % 2 == 0 else 4))
    print("stream N L classes hot_visits capped/bounded capacity=4,8,16 median/pair ratios k=1,2,3,4,6")
    sample("period", period, 1 << 12, 8)
    for e in (12, 16, 18):
        n = 1 << e
        print("control edits", n, sum(x[i] != p[i] for i in range(n, 2*n)))
        for length in ((e-1).bit_length()*2, (e-1).bit_length()*2+2):
            sample("primes", p, n, length, hi[2*n+length]-lo[n+length])
            sample("sparse", x, n, length, SCALE*(control[2*n+length]-control[n+length]))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks")
    main()
