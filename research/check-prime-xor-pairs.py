#!/usr/bin/env python3
"""Separate the diagonal, exactly two surviving prime signs and all higher products.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
"""

from collections import Counter
from fractions import Fraction
from math import lcm
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name('check-prime-xor.py')))
odd_primes = helpers['odd_primes']
compute = helpers['compute']


def coefficients(length, rank):
    """Integer multipliers on x[m+t] x[m+t+k] after scaling by L²·4^L."""
    terms = Counter()
    for h in range(1, length):
        period = 2*lcm(rank, h)
        for k in range(period, rank+h+length, period):
            degree = k-rank-h
            for a in range(length-degree):
                # All r > a + degree. Both orders of the shifts count.
                weight = 2*((1 << (2*(length-a-degree))) - 1)//3
                for i in range(length-h):
                    terms[i+a, k] += weight
    return terms


def brute_coefficients(length, rank):
    """Enumerate every mark of every length and cancel repeated offsets."""
    terms = Counter()
    for r in range(1, length+1):
        for mark in range(1, 1 << r):
            pair = mark ^ (mark << rank)
            for i in range(length):
                for j in range(length):
                    if i == j:
                        continue
                    mask = (pair << i) ^ (pair << j)
                    if mask.bit_count() == 2:
                        t = (mask & -mask).bit_length() - 1
                        terms[t, mask.bit_length()-1-t] += 1 << (2*(length-r))
    return terms


def two_signs(primes, n):
    """No physical cutoff is needed. Terms at ranks d > 2L-2 vanish identically."""
    length = n.bit_length()
    signs = [1 if p % 4 == 1 else -1 for p in primes]
    total = Fraction()
    nearest = Fraction()
    for d in range(1, min(n, 2*length-1)):
        terms = coefficients(length, d)
        if not terms:
            continue
        bands = Counter()
        for m in range(n-d):
            b = (primes[m+d]-primes[m]+length-1)//length
            bands[b] += sum(w*signs[m+t]*signs[m+t+k] for (t, k), w in terms.items())
        part = sum(Fraction(value, 1 << b) for b, value in bands.items())
        total += part
        if d == 1:
            nearest = part
    scale = n*length**2 << (2*length)
    return total/scale, nearest/scale


def interval(x, radius=0):
    scale = 10**8
    lo = (scale*(x-radius))//1
    hi = -((-scale*(x+radius))//1)
    def decimal(i):
        sign = '-' if i < 0 else ''
        whole, fraction = divmod(abs(i), scale)
        return f'{sign}{whole}.{fraction:08d}'
    return f'[{decimal(lo)}, {decimal(hi)}]'


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks')
    for length in range(1, 9):
        for d in range(1, 2*length+4):
            terms = coefficients(length, d)
            assert terms == brute_coefficients(length, d)
            assert 81*sum(terms.values()) <= 160*length*4**length
    print('96 exact coefficient tables checked by exhaustive marks and shift pairs')
    print('N | centered | two signs | two signs at d=1 | four or more signs')
    for n in (2, 4, 16, 64, 256, 1024, 4096, 16384):
        size = n + 2*n.bit_length() - 2
        primes = odd_primes(size)
        bits = [int(p % 4 == 3) for p in primes]
        values, loss = compute(primes, [bits, [j % 2 for j in range(size)]], n, 24)
        centered = values[0]-values[-1]
        total, nearest = two_signs(primes, n)
        print(n, interval(centered, loss), interval(total), interval(nearest),
              interval(centered-total, loss), sep=' | ', flush=True)
