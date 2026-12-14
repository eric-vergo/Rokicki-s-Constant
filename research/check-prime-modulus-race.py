#!/usr/bin/env python3
"""Check centered prime windows and the prime-modulus test by exact arithmetic.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""
from fractions import Fraction as F
from functools import cache
from math import isqrt

COS = (1, 0, -1, 0)
SIN = (0, 1, 0, -1)


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def divide(poly, divisor):
    """Division in ascending powers by a monic integer polynomial."""
    rem = list(poly)
    quot = [0] * (len(poly) - len(divisor) + 1)
    for i in reversed(range(len(quot))):
        quot[i] = rem.pop()
        for j, a in enumerate(divisor[:-1]):
            rem[i+j] -= quot[i] * a
    return quot, rem


@cache
def cyclotomic(n):
    p = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            p, rem = divide(p, cyclotomic(d))
            assert not any(rem)
    return p


@cache
def discrete_log(q):
    return next(t for g in range(2, q)
                if len(t := {pow(g, i, q): i for i in range(q-1)}) == q-1)


def norm_square(exponents, order):
    coeff = [0] * order
    for i in exponents:
        for j in exponents:
            coeff[(i-j) % order] += 1
    return coeff


def check_completion(width, q):
    """Primitive Gauss magnitudes and shifted Fejér masses, without floats."""
    assert width < q <= 2*width
    order = q*(q-1)
    for j in range(1, q-1):
        exps = [q*j*log + (q-1)*r for r, log in discrete_log(q).items()]
        coeff = norm_square(exps, order)
        coeff[0] -= q
        assert not any(divide(coeff, cyclotomic(order))[1])
    for shift in (-q, q):
        total = [0] * (4*q)
        for r in range(q):
            a = shift + 4*r
            coeff = norm_square([a*j for j in range(width)], 4*q)
            for h in range(1-width, width):
                term = width-abs(h)
                coeff[(a*h) % (4*q)] -= term
                total[(a*h) % (4*q)] += term
            assert not any(coeff)
        total[0] -= q*width
        assert not any(divide(total, cyclotomic(4*q))[1])


def character_error(primes, q, weight, h_weight):
    """Contract prime and shift character sums, then reduce modulo Φ_(q−1)."""
    order = q-1
    log = discrete_log(q)
    total = [0] * order
    for j in range(1, order):
        left = [0] * order
        right = [0] * order
        for p in primes:
            left[j*log[p % q] % order] += weight[p]
        for h, w in h_weight.items():
            if h:
                right[-j*log[-h % q] % order] += w
        for r, x in enumerate(left):
            for s, y in enumerate(right):
                total[(r+s) % order] += x*y
    _, rem = divide(total, cyclotomic(order))
    assert not any(rem[1:])
    return rem[0]


def check(n, primes, width, moduli, mean, expected=None):
    x, y = primes[n], primes[2*n]
    shell = primes[n:2*n]
    assert width < min(moduli) <= max(moduli) < x and all(map(prime, moduli))
    test = range(x-width, y+width)
    signal = {p: SIN[p % 4]-mean for p in shell}
    weight = {p: 1-mean*SIN[p % 4] for p in shell}
    lam = {k: sum(F(1-q*(k % q == 0), q-1) for q in moduli) for k in test}
    mixed = energy = norm = 0
    for start in range(test.start-width+1, test.stop):
        window = range(max(start, test.start), min(start+width, test.stop))
        u = sum(signal.get(k, 0) for k in window)
        v = sum(SIN[k % 4]*lam[k] for k in window)
        w = sum(COS[k % 4]*lam[k] for k in window)
        mixed += u*v
        energy += u*u
        norm += v*v+w*w
    hw = {h: (width-abs(h))*COS[h % 4] for h in range(1-width, width)}
    assert mixed == sum(w*sum(weight[p]*lam[p+h] for p in shell) for h, w in hw.items())
    assert norm == sum(w*sum(lam[k]*lam[k+h] for k in test if k+h in test)
                       for h, w in hw.items())
    assert mixed*mixed <= energy*norm

    mass = sum(weight.values())
    diagonal = width*mass*sum(F(1, q-1) for q in moduli)
    off = -(sum(hw.values())-width)*mass*sum(F(1, (q-1)**2) for q in moduli)
    error = -sum(F(q, (q-1)**2)*character_error(shell, q, weight, hw) for q in moduli)
    assert mixed == diagonal + off + error
    if expected is not None:
        assert (mixed, diagonal, energy, norm) == expected
    main = sum(w*(len(test)-abs(h))*sum(F(q*(h == 0)-1, (q-1)**2) for q in moduli)
               for h, w in hw.items())
    assert abs(norm-main) <= 9*len(moduli)**2 * width**2
    return mixed, diagonal, off, error


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks")
    ps = [p for p in range(3, 3000, 2) if prime(p)]
    check_completion(4, 5)
    check(3, ps, 4, (5,), F(1, 3), (F(10, 3), F(8, 3), F(64, 9), F(77, 4)))
    print("Single-prime example [11, 19) passed.")
    for n, qs in [(11, (7, 11, 13)), (51, (11, 13, 17)), (137, (13, 17, 19))]:
        for h in (1, 2, 3, 4, 5, min(qs)-1):
            for m in (-1, F(-2, 5), 0, 1, F(1, 3)):
                result = check(n, ps, h, qs, m)
        qs = tuple(q for q in range(h+1, 2*h+1) if prime(q))
        for q in qs:
            check_completion(h, q)
        for m in (-1, F(-2, 5), 0, 1, F(1, 3)):
            result = check(n, ps, h, qs, m)
        print(f"[{ps[n]}, {ps[2*n]}) with {n} primes: 35 checks and completion passed.")
        print(f"  H={h}, m={m}, q={qs}: mixed = diagonal + off + error")
        print(" ", result[0], "=", result[1], "+", result[2], "+", result[3])
