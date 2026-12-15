#!/usr/bin/env python3
"""Exact prime XOR collision checks and certified numerical brackets.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random


def odd_primes(count):
    limit = max(32, 2 * count * count.bit_length())
    while True:
        flags = bytearray(b'\1') * limit
        for p in range(2, isqrt(limit - 1) + 1):
            if flags[p]:
                flags[p*p::p] = bytes((limit - 1 - p*p)//p + 1)
        primes = [p for p in range(3, limit, 2) if flags[p]]
        if len(primes) >= count:
            return primes[:count]
        limit *= 2


def pair_numerator(xor, length):
    """Scale the pair statistic by L²·4^L. The lowest bit is the first digit."""
    # Each shift agrees with itself at every tested length.
    same = length * ((1 << length) - 1)
    sentinel = 1 << length
    for delta in range(1, length):
        diff = xor ^ (xor >> delta)
        for _ in range(length - delta):
            masked = diff | sentinel
            prefix = (masked & -masked).bit_length() - 1
            same += 2 * (sentinel - (sentinel >> prefix))
            diff >>= 1
    return (same << length) - length**2 * ((1 << (2 * length)) - 1)//3


def brute(bits, m, n, length):
    total = Fraction()
    walsh = Fraction()
    for r in range(1, length + 1):
        words = [tuple(bits[m+i+k] ^ bits[n+i+k] for k in range(r)) for i in range(length)]
        counts = Counter(words)
        collision = Fraction(sum(c*c for c in counts.values()), length**2)
        total += (collision - Fraction(1, 2**r)) / 2**r
        for subset in product((0, 1), repeat=r):
            if any(subset):
                avg = sum((-1)**sum(a*b for a, b in zip(word, subset)) for word in words)
                walsh += Fraction(avg**2, length**2 * 4**r)
    assert total == walsh
    return total


def encode(bits, n, length):
    assert len(bits) >= n + 2*length - 2
    return [sum(b << j for j, b in enumerate(bits[i:i+2*length-1])) for i in range(n)]


def compute(primes, streams, n, bands):
    length = n.bit_length()
    encoded = [encode(bits, n, length) for bits in streams]
    sums = [0]*len(encoded)
    mass = 0
    cache = {}
    for m, p in enumerate(primes[:n]):
        for k in range(m+1, n):
            gap = primes[k] - p
            band = (gap+length-1)//length
            if band > bands:
                break
            weight = 1 << (bands-band)
            mass += weight
            for j, codes in enumerate(encoded):
                xor = codes[m] ^ codes[k]
                if xor not in cache:
                    cache[xor] = pair_numerator(xor, length)
                sums[j] += weight * cache[xor]
    norm = n << bands
    scale = length**2 << (2*length)
    values = [Fraction(x, norm*scale) for x in sums]
    assert all(x >= 0 for x in values)
    mass = Fraction(mass, norm)
    periodic = Fraction(pair_numerator(0, length), scale) * mass
    assert values[1] == periodic
    # With independent fair bits, each nonidentical shift pair agrees with
    # probability 2^-r, including when the two XOR words overlap.
    expectation = periodic / length
    loss = Fraction((length+1)//2, 1 << bands)
    if primes[n-1] - primes[0] <= bands*length:
        loss = Fraction(0)
    return values + [expectation], loss


def tests():
    checked = 0
    for length in range(1, 6):
        for xor in range(1 << (2*length-1)):
            bits = [0]*(2*length-1) + [(xor >> j) & 1 for j in range(2*length-1)]
            assert brute(bits, 0, 2*length-1, length) == Fraction(
                pair_numerator(xor, length), length**2 << (2*length))
            checked += 1
    print(f'{checked} pair patterns agree by direct counting, sign products and common prefixes')
    for length, gap in ((1, 1), (2, 1), (2, 3), (3, 1), (3, 2)):
        size = gap + 2*length - 1
        expected = Fraction(pair_numerator(0, length), length**3 << (2*length))
        average = sum(brute(bits, 0, gap, length) for bits in product((0, 1), repeat=size))
        assert average / 2**size == expected
    print('Exact fair expectation checked on five overlapping or disjoint layouts')
    for n in (1, 2, 3, 4, 7, 8, 16):
        length = n.bit_length()
        size = n + 2*length - 2
        primes = odd_primes(size)
        assert primes == [p for p in range(3, primes[-1]+1)
                          if all(p % d for d in range(2, p))]
        bits = [int(p % 4 == 3) for p in primes]
        exact = sum((brute(bits, m, k, length) *
                     Fraction(1, 2**(1+(primes[k]-primes[m]-1)//length))
                     for k in range(n) for m in range(k)), Fraction()) / n
        for bands in (1, 2, 4, 24):
            values, loss = compute(primes, [bits, [j % 2 for j in range(size)]], n, bands)
            assert values[0] <= exact <= values[0]+loss
        print(f'N={n} exact {exact}')


def bracket(x, loss):
    q = 10**8
    lo = (q*x)//1
    hi = -((-q*(x+loss))//1)
    return f'[{lo//q}.{lo%q:08d}, {hi//q}.{hi%q:08d}]'


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks')
    tests()
    print('N | prime signs | alternating | repeated 1000 | random seed 6203 | fair expectation')
    for n in (64, 256, 1024, 4096, 16384):
        size = n + 2*n.bit_length() - 2
        primes = odd_primes(size)
        rng = Random(6203)
        streams = [[int(p % 4 == 3) for p in primes], [j % 2 for j in range(size)],
                   [int(j % 4 == 0) for j in range(size)], [rng.getrandbits(1) for _ in range(size)]]
        values, loss = compute(primes, streams, n, 24)
        print(n, *(bracket(x, loss) for x in values), sep=' | ', flush=True)
