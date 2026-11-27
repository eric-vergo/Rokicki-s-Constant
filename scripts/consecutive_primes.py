#!/usr/bin/env python3
"""Residue patterns of consecutive primes over disjoint ranges (segmented sieve).

All counts are exact integers from a segmented sieve of Eratosthenes. Only the columns
labelled "LO-S" (and the `predict` subcommand) are heuristic: they evaluate the
Lemke Oliver-Soundararajan conjecture, described at the end of this docstring. None of
these predictions is a theorem.

Labels. Fix a modulus q and a labelling of the units mod q (--classes):

    residue          p mod q                                   (any q >= 2)
    quadratic        Legendre symbol (p/q) = +1 or -1          (q an odd prime)
    quartic          quartic residue symbol, written 1, i, -1, -i, normalised by the
                     least primitive root g mod q: (g/q)_4 = i  (q a prime, q = 1 mod 4)
    quartic-residue  "res" if p is a fourth power mod q, else "non"  (q prime, q = 1 mod 4)
    --partition      an explicit partition of the units, e.g. "1,4|2,3"

Primes dividing q are not labelled. They are reported as "ramified" by `count` and are
skipped everywhere else, so "consecutive primes" means consecutive primes coprime to q.
For q = 4 the label sequence is the binary digit sequence of Rokicki's constant (3 = digit 1).

Ranges. Each --range LO:HI is a half-open interval [LO, HI). By default an r-tuple, a run,
or an error sample belongs to the range containing its *first* prime, and the sieve looks
past HI (and, for runs, before LO) as needed. Hence the counts over disjoint ranges that
tile an interval add up exactly to the counts over that interval, and the "total" block is
their sum. With --whole (transitions, words, errors) a tuple is counted only when *all* its
primes lie in [LO, HI); tuples straddling a range boundary are then counted nowhere. For
example, transitions over 0:10^6 counts 78,497 pairs (one per odd prime below 10^6, the
last pair ending at 1,000,003), and with --whole it counts the 78,496 pairs of consecutive
odd primes both below 10^6. Numbers may be written as 1000000, 1_000_000, 1e6 or 10^6.

Subcommands:

    count        number of primes in each label class
    transitions  counts of consecutive label pairs (a, b), as a matrix, with LO-S predictions
    words        counts of label words of length --length, with LO-S predictions
    runs         histogram of maximal runs of equal labels, per label, and the longest runs
    errors       histogram of the normalised errors of Rokicki's constant (q = 4 only)
    predict      LO-S constants and predicted counts at cutoffs --at X (no sieving)

Normalised errors (errors). Write 3 = p'_1 < p'_2 = 5 < p'_3 = 7 < ... for the odd primes,
b_j = 1 if p'_j = 3 (mod 4) and 0 otherwise, so that rho = sum_{j>=1} b_j 2^-j. For N >= 0
let S_N = sum_{j<=N} b_j 2^-j be the N-bit truncation and

    E_N = 2^N (rho - S_N) = 0.b_{N+1} b_{N+2} ...   (binary),

the binary shift of rho by N places. E_N lies strictly between 0 and 1 (both classes mod 4
contain infinitely many primes), and for --bits k the bin index floor(2^k E_N) is exactly
the k-bit integer b_{N+1} ... b_{N+k}, read off the next k odd primes after the first N.
The sample E_N is attributed to its starting prime p'_{N+1}: a range [LO, HI) samples every
N with LO <= p'_{N+1} < HI (with --whole, also p'_{N+k} < HI). So N is the number of odd
primes below the starting prime, and range 0:HI starts at N = 0, E_0 = rho. Bin i counts
the samples with E_N in the half-open interval [i / 2^k, (i + 1) / 2^k). The counts come
from the same word count as `words --mod 4 --length k`.

LO-S conjecture. Lemke Oliver and Soundararajan (Unexpected biases in the distribution of
consecutive primes, Proc. Natl. Acad. Sci. USA 113 (2016), E4446-E4454, arXiv:1603.03720;
equation numbers below are those of the arXiv version) conjecture (Main Conjecture) that
for residues a = (a_1, ..., a_r) mod q the number of consecutive primes
p_n < ... < p_{n+r-1} with p_n <= x and p_{n+i-1} = a_i mod q is

    li(x) / phi(q)^r * (1 + c1(q; a) L2 / L + c2(q; a) / L + O(L^(-7/4))),
    L = log x,  L2 = log log x,
    c1(q; a) = (phi(q) / 2) * ((r - 1) / phi(q) - #{1 <= i < r : a_i = a_{i+1}}).

The constant c2(q; (a, b)) for r = 2 is computed here from Proposition 2.1 and (2.20):

    c2 / q = -eps(a, b) / phi + S(b - a) + B(b - a) - 1 / (2 phi)
             - (1/phi) sum_{(v+a, q)=1} S(v) - (1/phi) sum_{(v-b, q)=1} S(v)
             + (1/phi^2) sum_{v1, v2 units} S(v2 - v1),

where S(v) = S_0^c(q, v) is the constant of Proposition 2.1, B(v) = 1/2 - v/q for
1 <= v <= q, and eps(a, b) = #{0 < t < h : (t + a, q) = 1} - phi h / q for h = b - a mod q.
S_0^c involves L(0, chi) L(1, chi) A_{q,chi} over the non-principal characters chi modulo
q / (q, v); L(0, chi) and L(1, chi) are exact finite sums (Gauss's digamma theorem), and
the Euler product A_{q,chi} = prod_{p | q} (1 - chi(p)/p) prod_{p not | q}
(1 - (1 - chi(p))^2 / (p - 1)^2) is taken over the primes up to 2^20 with a residue-averaged
tail correction (truncation error of order 1e-9 in c2). For r >= 3 the Main Conjecture
gives c2(q; a) = sum_i c2(q; (a_i, a_{i+1})) + (phi/2) sum_{j=1}^{r-2} (1/j)
((r-1-j)/phi - #{i : a_i = a_{i+j+1}}); for r = 1 the secondary terms vanish. A label
word aggregates the residue tuples mapping to it, giving

    share = #tuples / phi(q)^r,  c1 share = sum c1(q; a) / phi(q)^r,  c2 share = sum c2 / phi^r.

The c1 and c2 shares each sum to zero over all words. c2 is available for q <= 1000.

Predictions over a range [LO, HI) (columns of transitions and words):

    LO-S first order   N * (share + c1 share * m2), where N is the observed number of
                       tuples whose first prime lies in the range and m2 is the mean of
                       loglog p / log p over those first primes. The c2 term is omitted.
    LO-S with c2       N * (share + c1 share * m2 + c2 share * m1), m1 the mean of 1 / log p
                       over the same first primes. This uses the density of the Main
                       Conjecture at each first prime; differentiating the cumulative
                       formula adds a relative O(L2 / L^2) term, of lower order than c2 / L.
                       Normalising by the observed N is consistent because the shares of
                       c1 and c2 both sum to zero.
    asymptotic         F(HI) - F(LO), F(x) = li(x) (share + c1 share L2/L + c2 share / L)
                       for x > 2 and F(x) = 0 for x <= 2: the Main Conjecture at the two
                       cutoffs, not normalised by N, so disjoint ranges add up coherently.
                       The first-order variant drops the c2 term.
    refined (2.16)     for r = 2 and q <= 32 only: the integral (2.16) over [LO, HI), in
                       the form described on p. 15 of the paper (the geometric series in h
                       summed exactly, S_0(q, v; H) replaced by the main terms of
                       Proposition 2.1). The integrand needs log y > q / phi(q); below
                       y0 = max(100, exp(2 q / phi(q))) the uniform main term
                       share * (li(y) - li(2)) is used instead.

Each prediction is a heuristic from a conjecture, none is a proved arithmetic statement.

Usage:
    python3 scripts/consecutive_primes.py SUBCOMMAND [--range LO:HI ...] [--mod Q]
            [--classes NAME | --partition SPEC] [--length L] [--bits K] [--whole]
            [--at X ...] [--json]

Examples:
    python3 scripts/consecutive_primes.py count --range 0:10^6
    python3 scripts/consecutive_primes.py transitions --mod 4 --range 0:10^6
    python3 scripts/consecutive_primes.py transitions --mod 5 --classes quadratic
    python3 scripts/consecutive_primes.py words --mod 5 --classes quartic --length 3
    python3 scripts/consecutive_primes.py runs --range 0:10^6 --range 10^6:2*10^6
    python3 scripts/consecutive_primes.py errors --range 0:10^6 --bits 4
    python3 scripts/consecutive_primes.py transitions --range 0:10^6 --whole
    python3 scripts/consecutive_primes.py predict --mod 5 --at 10^9

Dependencies: Python 3 standard library only. Output is deterministic.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
"""

import argparse
import cmath
import itertools
import json
import math
import re
import sys
from collections import Counter, deque
from fractions import Fraction

DEFAULT_SEGMENT = 1 << 18
MAX_BOUND = 10 ** 13  # largest accepted range end; base primes stay below 3.2 * 10^6
MAX_CUTOFF = 10 ** 18  # largest accepted --at
MAX_WORD_LENGTH = 24
MAX_WORDS_SHOWN = 4096
C2_MAX_MOD = 1000  # largest modulus with c2 constants
REFINED_MAX_MOD = 32  # largest modulus with the refined integral (2.16)
EULER_LIMIT = 1 << 20  # primes up to here enter the Euler products A_{q,chi} term by term
EULER_SMALL = 50  # primes up to here, and those dividing q, enter as exact factors
EULER_TERMS = 6  # terms of the logarithm series for EULER_SMALL < p <= EULER_LIMIT
QUAD_NODES = 8  # Gauss-Legendre nodes per panel of the refined integral
QUAD_PANEL = 0.25  # panel width in log y
EULER_GAMMA = 0.57721566490153286061

# ---------------------------------------------------------------------------------------
# Sieve
# ---------------------------------------------------------------------------------------


def small_primes(n):
    """All primes <= n (plain sieve of Eratosthenes)."""
    if n < 2:
        return []
    flags = bytearray(b"\x01") * (n + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if flags[p]:
            flags[p * p::p] = bytes(len(range(p * p, n + 1, p)))
    return list(itertools.compress(range(n + 1), flags))


def sieve_segment(a, b, base):
    """The primes in [a, b), given every prime <= sqrt(b - 1) in increasing order."""
    flags = bytearray(b"\x01") * (b - a)
    for i in range(a, min(b, 2)):
        flags[i - a] = 0
    for p in base:
        if p * p >= b:
            break
        start = max(p * p, -(-a // p) * p)  # first multiple of p in [a, b), at least p^2
        if start < b:
            flags[start - a::p] = bytes(len(range(start - a, b - a, p)))
    return itertools.compress(range(a, b), flags)


def primes_from(start, stop=None, segment=DEFAULT_SEGMENT):
    """The primes p with start <= p (< stop, if given), in increasing order."""
    a = max(start, 0)
    base, base_limit = [], 1
    while stop is None or a < stop:
        b = a + segment if stop is None else min(a + segment, stop)
        need = math.isqrt(b - 1) if b > 1 else 0
        if need > base_limit:
            base_limit = max(need, 2 * base_limit)
            base = small_primes(base_limit)
        yield from sieve_segment(a, b, base)
        a = b


def previous_prime(n, keep, segment=DEFAULT_SEGMENT):
    """The largest prime p < n with keep(p), or None."""
    width = 64
    hi = n
    while hi > 2:
        lo = max(0, hi - width)
        found = [p for p in primes_from(lo, hi, segment) if keep(p)]
        if found:
            return found[-1]
        hi, width = lo, 2 * width
    return None


# ---------------------------------------------------------------------------------------
# Labellings
# ---------------------------------------------------------------------------------------


class Labelling:
    """A map from the units mod q to labels; label_of(p) is None when p divides q."""

    def __init__(self, q, name, table, order):
        self.q = q
        self.name = name
        self.table = table  # residue -> label, for every unit mod q
        self.labels = order  # labels in display order
        self.classes = {lab: sorted(a for a, b in table.items() if b == lab) for lab in order}
        self.phi = len(table)

    def label_of(self, p):
        return self.table.get(p % self.q)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def least_primitive_root(q):
    """Least primitive root of the prime q."""
    factors = {f for f in small_primes(q) if (q - 1) % f == 0}
    return next(g for g in range(2, q)
                if all(pow(g, (q - 1) // f, q) != 1 for f in factors))


def make_labelling(q, classes, partition):
    units = [a for a in range(q) if math.gcd(a, q) == 1]
    if partition is not None:
        groups = [g.strip() for g in partition.split("|")]
        table = {}
        for g in groups:
            if not re.fullmatch(r"\d+(,\d+)*", g):
                raise ValueError(f"bad partition group {g!r}; expected e.g. 1,4|2,3")
            for a in (int(x) for x in g.split(",")):
                if a not in units:
                    raise ValueError(f"{a} is not a unit mod {q}")
                if a in table:
                    raise ValueError(f"{a} appears twice in the partition")
                table[a] = g
        if set(table) != set(units):
            missing = sorted(set(units) - set(table))
            raise ValueError(f"partition misses the units {missing}")
        return Labelling(q, "partition " + partition, table, groups)
    if classes == "residue":
        return Labelling(q, "residue", {a: str(a) for a in units}, [str(a) for a in units])
    if not is_prime(q) or q == 2:
        raise ValueError(f"--classes {classes} needs an odd prime modulus")
    if classes == "quadratic":
        table = {a: "+1" if pow(a, (q - 1) // 2, q) == 1 else "-1" for a in units}
        return Labelling(q, classes, table, ["+1", "-1"])
    if q % 4 != 1:
        raise ValueError(f"--classes {classes} needs a prime modulus q = 1 (mod 4)")
    if classes == "quartic":
        g = least_primitive_root(q)
        names = ["1", "i", "-1", "-i"]
        index = {pow(g, k * (q - 1) // 4, q): names[k] for k in range(4)}
        table = {a: index[pow(a, (q - 1) // 4, q)] for a in units}
        return Labelling(q, f"quartic (least primitive root {g} has symbol i)", table, names)
    if classes == "quartic-residue":
        table = {a: "res" if pow(a, (q - 1) // 4, q) == 1 else "non" for a in units}
        return Labelling(q, classes, table, ["res", "non"])
    raise ValueError(f"unknown classes {classes!r}")


# ---------------------------------------------------------------------------------------
# Exact summation and elementary special functions
# ---------------------------------------------------------------------------------------


class ExactSum:
    """Exact running sum of floats: every finite double is an integer multiple of 2^-1074,
    so the sum is kept as one integer and rounded once, correctly, on request."""

    __slots__ = ("n",)
    SHIFT = 1074

    def __init__(self):
        self.n = 0

    def add(self, x):
        num, den = x.as_integer_ratio()
        self.n += num << (self.SHIFT + 1 - den.bit_length())

    def merge(self, other):
        self.n += other.n
        return self

    def value(self):
        return float(Fraction(self.n, 1 << self.SHIFT))


def csum(values):
    """Sum of complex numbers, real and imaginary parts by math.fsum."""
    values = list(values)
    return complex(math.fsum(z.real for z in values), math.fsum(z.imag for z in values))


def li(x):
    """The logarithmic integral li(x) = Ei(log x) for x > 1 (Ramanujan's series)."""
    lx = math.log(x)
    term, inner, terms = 1.0, 0.0, []
    for n in range(1, 400):
        term *= lx / n
        if n % 2:
            inner += 1.0 / n
        t = term * inner / 2 ** (n - 1)
        terms.append(t if n % 2 else -t)
        if n > 2 * lx and abs(t) < 1e-18 * abs(math.fsum(terms)):
            break
    return EULER_GAMMA + math.log(lx) + math.sqrt(x) * math.fsum(terms)


def expint_e1(z):
    """The exponential integral E_1(z) = int_z^oo e^-t / t dt for z >= 1 (continued
    fraction)."""
    f = 0.0
    for n in range(80, 0, -1):
        f = n / (1 + n / (z + f))
    return math.exp(-z) / (z + f)


def digamma_rational(a, m):
    """psi(a/m) for integers 0 < a < m, by Gauss's digamma theorem."""
    s = math.fsum(math.cos(2 * math.pi * n * a / m) * math.log(math.sin(math.pi * n / m))
                  for n in range(1, (m - 1) // 2 + 1))
    return -EULER_GAMMA - math.log(2 * m) - math.pi / 2 / math.tan(math.pi * a / m) + 2 * s


def gauss_legendre(n):
    """Nodes and weights of the n-point Gauss-Legendre rule on [-1, 1]."""
    rule = []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        p0, p1 = 1.0, x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        dp = n * (x * p1 - p0) / (x * x - 1)
        rule.append((x, 2 / ((1 - x * x) * dp * dp)))
    return rule


# ---------------------------------------------------------------------------------------
# Dirichlet characters and L-values
# ---------------------------------------------------------------------------------------


def factorize(n):
    """{p: k} with n = prod p^k (trial division; n >= 1)."""
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def von_mangoldt(n):
    f = factorize(n)
    return math.log(next(iter(f))) if len(f) == 1 else 0.0


def root_of_unity(k, n):
    """exp(2 pi i k / n), exact when it is one of 1, i, -1, -i."""
    k %= n
    if 4 * k % n == 0:
        return (1 + 0j, 1j, -1 + 0j, -1j)[4 * k // n]
    return cmath.exp(2j * math.pi * k / n)


def unit_group_generators(m):
    """Pairs (g, n): (Z/m)^* is the direct product of the cyclic groups <g> of order n."""
    gens = []
    for p, k in sorted(factorize(m).items()):
        pk = p ** k
        rest = m // pk

        def lift(g):  # g mod p^k and 1 mod m / p^k
            return (1 + rest * ((g - 1) * pow(rest, -1, pk))) % m

        if p == 2:
            if k >= 2:
                gens.append((lift(pk - 1), 2))
            if k >= 3:
                gens.append((lift(5), pk // 4))
        else:
            order = pk - pk // p
            fs = list(factorize(order))
            g = next(g for g in range(2, pk)
                     if g % p and all(pow(g, order // f, pk) != 1 for f in fs))
            gens.append((lift(g), order))
    return gens


def dirichlet_characters(m):
    """The phi(m) Dirichlet characters mod m as value lists chi[0 .. m-1], principal first."""
    gens = unit_group_generators(m)
    logs = {1 % m: ()}
    for g, n in gens:
        new = {}
        for a, e in logs.items():
            x = a
            for t in range(n):
                new[x] = e + (t,)
                x = x * g % m
        logs = new
    exponent = math.lcm(*(n for _, n in gens)) if gens else 1
    roots = [root_of_unity(k, exponent) for k in range(exponent)]
    scale = [exponent // n for _, n in gens]
    chars = []
    for j in itertools.product(*(range(n) for _, n in gens)):
        values = [0j] * m
        for a, e in logs.items():
            values[a] = roots[sum(ji * ei * s for ji, ei, s in zip(j, e, scale)) % exponent]
        chars.append(values)
    return chars


_DIGAMMA = {}


def l_values(chi, m):
    """(L(0, chi), L(1, chi)) for a non-principal character chi mod m (exact finite sums:
    L(s, chi) = m^-s sum_a chi(a) zeta(s, a/m) with zeta(0, x) = 1/2 - x and
    L(1, chi) = -(1/m) sum_a chi(a) psi(a/m))."""
    if m not in _DIGAMMA:
        _DIGAMMA[m] = [0.0] + [digamma_rational(a, m) for a in range(1, m)]
    psi = _DIGAMMA[m]
    l0 = -csum(chi[a] * a for a in range(1, m)) / m
    l1 = -csum(chi[a] * psi[a] for a in range(1, m) if chi[a]) / m
    return l0, l1


# ---------------------------------------------------------------------------------------
# Lemke Oliver-Soundararajan constants (Proposition 2.1, equation (2.20))
# ---------------------------------------------------------------------------------------


class SecondOrderConstants:
    """The constants S_0^c(q, v) of Proposition 2.1, eps_q(a, b) of (2.7), c1 and c2 of
    the Main Conjecture for unit pairs (a, b) mod q, and the integrand of (2.16)."""

    def __init__(self, q, euler_limit=EULER_LIMIT):
        self.q = q
        self.units = [a for a in range(q) if math.gcd(a, q) == 1]
        self.phi = phi = len(self.units)
        self.euler_limit = euler_limit
        self._power_sums = self._euler_power_sums()
        self.max_imaginary = 0.0  # largest |Im| discarded from real quantities
        self._chars = {}  # m -> [(chi, L(0, chi) L(1, chi) A_{q,chi})], chi non-principal
        self.s0c = [self._s0c(v) for v in range(q)]
        self.eps = {}
        self.c1 = {}
        self.c2 = {}
        s = self.s0c
        shifted_a = {a: math.fsum(s[(u - a) % q] for u in self.units) for a in self.units}
        shifted_b = {b: math.fsum(s[(u + b) % q] for u in self.units) for b in self.units}
        differences = Counter((v2 - v1) % q for v1 in self.units for v2 in self.units)
        double = math.fsum(s[v] * k for v, k in differences.items())
        is_unit = [math.gcd(t, q) == 1 for t in range(2 * q)]
        for a in self.units:
            # below[h] = #{0 < t < h : (t + a, q) = 1} for 1 <= h <= q
            below = [0, 0]
            for t in range(1, q):
                below.append(below[-1] + is_unit[t + a])
            for b in self.units:
                h = (b - a) % q or q
                eps = below[h] - Fraction(phi * h, q)
                self.eps[a, b] = eps
                self.c1[a, b] = Fraction(phi, 2) * (Fraction(1, phi) - (a == b))
                self.c2[a, b] = q * math.fsum([
                    -float(eps) / phi, s[(b - a) % q], self.bq(b - a), -1 / (2 * phi),
                    -shifted_a[a] / phi, -shifted_b[b] / phi, double / phi ** 2])
        self._refined = None

    def bq(self, v):
        """B_q(v) = 1/2 - v/q for 1 <= v <= q, extended periodically."""
        return 0.5 - ((v % self.q) or self.q) / self.q

    def _euler_power_sums(self):
        """For each residue r mod q: [sum of (p - 1)^(-2k), k = 1 .. EULER_TERMS] over the
        primes EULER_SMALL < p <= euler_limit not dividing q."""
        lists = {}
        for p in small_primes(self.euler_limit):
            if p > EULER_SMALL and self.q % p:
                lists.setdefault(p % self.q, []).append(1.0 / ((p - 1) * (p - 1)))
        return {r: [math.fsum(x ** k for x in xs) for k in range(1, EULER_TERMS + 1)]
                for r, xs in lists.items()}

    def euler_a(self, chi, m):
        """A_{q,chi} = prod_{p | q} (1 - chi(p)/p) prod_{p not | q} (1 - (1-chi(p))^2/(p-1)^2)
        for a character chi mod m, m | q. Primes p <= EULER_SMALL exactly, larger primes up
        to the Euler limit through the series of log(1 - c x), and the primes beyond through
        the mean of (1 - chi(p))^2 over the units mod q times E_1(log limit), the integral of
        1 / (t^2 log t) beyond the limit."""
        q = self.q
        prod = 1 + 0j
        for p in factorize(q):
            prod *= 1 - chi[p % m] / p
        for p in small_primes(EULER_SMALL):
            if q % p:
                prod *= 1 - (1 - chi[p % m]) ** 2 / (p - 1) ** 2
        terms = []
        for r, sums in self._power_sums.items():
            c = (1 - chi[r % m]) ** 2
            terms.extend(-c ** k * sums[k - 1] / k for k in range(1, EULER_TERMS + 1))
        mean_c = csum((1 - chi[u % m]) ** 2 for u in self.units) / self.phi
        terms.append(-mean_c * expint_e1(math.log(self.euler_limit)))
        return prod * cmath.exp(csum(terms))

    def _s0c(self, v):
        q, phi = self.q, self.phi
        d = math.gcd(v, q)
        if d == q:
            return math.fsum([phi / (2 * q) * math.log(q / (2 * math.pi)),
                              -phi / (2 * q) * math.fsum(math.log(p) / (p - 1)
                                                         for p in factorize(q)),
                              0.5])
        m = q // d
        if m not in self._chars:
            data = []
            for chi in dirichlet_characters(m)[1:]:
                l0, l1 = l_values(chi, m)
                data.append((chi, l0 * l1 * self.euler_a(chi, m)))
            self._chars[m] = data
        total = csum(chi[(v // d) % m].conjugate() * c for chi, c in self._chars[m])
        self.max_imaginary = max(self.max_imaginary, abs(total.imag))
        phi_m = len(self._chars[m]) + 1
        return math.fsum([-phi / (2 * q) * von_mangoldt(m) / phi_m, -self.bq(v),
                          total.real / phi_m])

    # The refined integral (2.16).

    def lower_limit(self):
        return max(100.0, math.exp(2 * self.q / self.phi))

    def _refined_setup(self):
        q, s = self.q, self.s0c
        top = 2 * q + 1

        def rho(n):
            return n % q or q

        setup = {}
        for a in self.units:
            for b in self.units:
                v = (b - a) % q
                b1, g1 = [[] for _ in range(top)], [0] * top
                for w in range(q):
                    for ok in (math.gcd(w + a, q) == 1, math.gcd(w - b, q) == 1):
                        if ok:
                            n = rho(v - w)
                            b1[n].append(s[w])
                            g1[n] += w == 0
                b2, g2 = [[] for _ in range(top)], [0] * top
                for u in range(q):
                    if math.gcd(u + a, q) != 1:
                        continue
                    for w in range(q):
                        if math.gcd(u + w + a, q) == 1:
                            n = rho(u) + rho(v - u - w)
                            b2[n].append(s[w])
                            g2[n] += w == 0
                setup[a, b] = (rho(v), v, float(self.eps[a, b]),
                               [math.fsum(x) for x in b1], g1,
                               [math.fsum(x) for x in b2], g2)
        return setup

    def refined_density(self, y):
        """{(a, b): integrand of (2.16) at y}: (q/phi^2) alpha^eps (D0 + D1 + D2) / log^2 y,
        with D0, D1, D2 from (2.13)-(2.15), the series in h summed exactly and S_0(q, v; H)
        replaced by the main terms of Proposition 2.1."""
        if self._refined is None:
            self._refined = self._refined_setup()
        q, phi = self.q, self.phi
        lg = math.log(y)
        alpha = 1 - q / (phi * lg)
        big_h = -q / (phi * math.log(alpha))
        epow = [math.exp(-n / big_h) for n in range(2 * q + 1)]
        geom = -1 / math.expm1(-q / big_h)  # sum_{k >= 0} e^(-k q / H)
        lam = -phi / (2 * q) * math.log(big_h)  # the log H term of S_0(q, 0; H)
        kappa = q / (phi * alpha * lg)
        out = {}
        for pair, (rv, v, eps, b1, g1, b2, g2) in self._refined.items():
            d0 = epow[rv] * geom + self.s0c[v] + (lam if v == 0 else 0.0)
            d1 = -kappa * geom * math.fsum(e * (x + g * lam) for e, x, g in zip(epow, b1, g1))
            d2 = (kappa * geom) ** 2 * math.fsum(e * (x + g * lam)
                                                 for e, x, g in zip(epow, b2, g2))
            out[pair] = q / phi ** 2 * alpha ** eps / lg ** 2 * (d0 + d1 + d2)
        return out

    def refined_integral(self, lo, hi):
        """{(a, b): predicted number of pairs with first prime in [lo, hi)} from (2.16):
        the integral over [max(lo, y0), hi), plus the uniform term (li(y) - li(2)) / phi^2
        over the part of [max(lo, 2), hi) below y0."""
        y0 = self.lower_limit()
        out = {pair: 0.0 for pair in itertools.product(self.units, repeat=2)}
        a, b = max(lo, 2), min(hi, y0)
        if a < b:
            base = (li(b) - li(a)) / self.phi ** 2
            for pair in out:
                out[pair] += base
        a = max(lo, y0)
        if a < hi:
            ua, ub = math.log(a), math.log(hi)
            panels = max(1, math.ceil((ub - ua) / QUAD_PANEL))
            width = (ub - ua) / panels
            acc = {pair: [] for pair in out}
            for i in range(panels):
                mid = ua + (i + 0.5) * width
                for x, w in gauss_legendre_rule():
                    u = mid + x * width / 2
                    y = math.exp(u)
                    for pair, f in self.refined_density(y).items():
                        acc[pair].append(w * width / 2 * f * y)
            for pair in out:
                out[pair] += math.fsum(acc[pair])
        return out


_GL_RULE = []


def gauss_legendre_rule():
    if not _GL_RULE:
        _GL_RULE.extend(gauss_legendre(QUAD_NODES))
    return _GL_RULE


class LOSModel:
    """Lemke Oliver-Soundararajan predictions for the label words of one length."""

    def __init__(self, lab, length, euler_limit=EULER_LIMIT):
        self.lab, self.length = lab, length
        self.constants = (SecondOrderConstants(lab.q, euler_limit)
                          if lab.q <= C2_MAX_MOD else None)
        self.has_refined = length == 2 and lab.q <= REFINED_MAX_MOD
        self._coeffs = {}
        if self.constants is not None:
            c2 = self.constants.c2
            self.pair_c2 = {(x, y): math.fsum(c2[a, b] for a in lab.classes[x]
                                              for b in lab.classes[y])
                            for x in lab.labels for y in lab.labels}

    def coefficients(self, word):
        """(share, c1 share, c2 share or None) of a label word."""
        if word not in self._coeffs:
            share, c1 = los_coefficients(word, self.lab)
            self._coeffs[word] = (share, c1, self._c2_share(word))
        return self._coeffs[word]

    def _c2_share(self, word):
        if self.constants is None:
            return None
        r, phi = len(word), self.lab.phi
        if r == 1:
            return 0.0
        sizes = [len(self.lab.classes[x]) for x in word]
        n = math.prod(sizes)
        terms = [self.pair_c2[word[i], word[i + 1]] * (n // (sizes[i] * sizes[i + 1]))
                 for i in range(r - 1)]
        # (phi/2) sum_j (1/j) ((r-1-j) n / phi - #{i : a_i = a_{i+j+1}} summed over tuples)
        for j in range(1, r - 1):
            repeats = sum(n // sizes[i] for i in range(r - j - 1) if word[i] == word[i + j + 1])
            terms.append(((r - 1 - j) * n - phi * repeats) / (2 * j))
        return math.fsum(terms) / phi ** r

    def cumulative(self, word, x):
        """(first-order, with c2) Main Conjecture counts li(x) (share + c1 share L2/L
        [+ c2 share / L]) of tuples with first prime <= x; zero for x <= 2."""
        share, c1, c2 = self.coefficients(word)
        if x <= 2:
            return 0.0, (0.0 if c2 is not None else None)
        lx = math.log(x)
        lix = li(x)
        first = lix * (float(share) + float(c1) * math.log(lx) / lx)
        return first, (first + lix * c2 / lx if c2 is not None else None)

    def range_predictions(self, words, lo, hi):
        """{word: (asymptotic first order, asymptotic with c2, refined)} over [lo, hi)."""
        refined = (self.constants.refined_integral(lo, hi) if self.has_refined else None)
        out = {}
        for w in words:
            f_hi, g_hi = self.cumulative(w, hi)
            f_lo, g_lo = self.cumulative(w, lo)
            r = None
            if refined is not None:
                r = math.fsum(refined[a, b] for a in self.lab.classes[w[0]]
                              for b in self.lab.classes[w[1]])
            out[w] = (f_hi - f_lo, None if g_hi is None else g_hi - g_lo, r)
        return out


def los_coefficients(word, lab):
    """(share, c1 share) of a label word, as exact Fractions (see the module docstring).

    Dynamic programming over positions: for each last residue a, the number of residue
    tuples ending in a that map to the word so far, and their total number of equal
    adjacent pairs."""
    r = len(word)
    count = {a: 1 for a in lab.classes[word[0]]}
    equal = {a: 0 for a in lab.classes[word[0]]}
    for w in word[1:]:
        total_count, total_equal = sum(count.values()), sum(equal.values())
        count, equal = ({a: total_count for a in lab.classes[w]},
                        {a: total_equal + count.get(a, 0) for a in lab.classes[w]})
    n, e = sum(count.values()), sum(equal.values())
    scale = Fraction(1, lab.phi ** r)
    c1_sum = Fraction((r - 1) * n - lab.phi * e, 2)
    return n * scale, c1_sum * scale


# ---------------------------------------------------------------------------------------
# Experiments (each returns a JSON-ready dict for one range)
# ---------------------------------------------------------------------------------------


def labelled_primes(lab, start, segment):
    """(p, label) for the primes p >= start coprime to q."""
    for p in primes_from(start, None, segment):
        x = lab.label_of(p)
        if x is not None:
            yield p, x


def run_count(lab, lo, hi, args):
    counts = Counter()
    ramified = 0
    total = 0
    for p in primes_from(lo, hi, args.segment_size):
        total += 1
        x = lab.label_of(p)
        if x is None:
            ramified += 1
        else:
            counts[x] += 1
    return {"primes": total, "ramified": ramified,
            "counts": {x: counts[x] for x in lab.labels}}


def word_counts(lab, lo, hi, length, segment, whole=False, weights=True):
    """Counter of label words of the given length starting at a labelled prime in [lo, hi)
    (and, if whole, ending below hi), the number of such words, and the exact sums
    (ExactSum) of loglog p / log p and of 1 / log p over their first primes."""
    counts = Counter()
    n = 0
    ll_sum, il_sum = ExactSum(), ExactSum()
    window = deque()
    for p, x in labelled_primes(lab, lo, segment):
        window.append((p, x))
        if len(window) < length:
            continue
        first = window[0][0]
        if (window[-1][0] if whole else first) >= hi:
            break
        counts[tuple(y for _, y in window)] += 1
        n += 1
        if weights:
            lp = math.log(first)
            ll_sum.add(math.log(lp) / lp)
            il_sum.add(1.0 / lp)
        window.popleft()
    return counts, n, (ll_sum, il_sum)


def predictions(model, words, n, ll_sum, il_sum, cumulative):
    rows = []
    mean_ll = ll_sum / n if n else 0.0
    mean_il = il_sum / n if n else 0.0

    def diff(observed, pred):
        return None if pred is None else round(observed - pred, 3)

    def rnd(x):
        return None if x is None else round(x, 3)

    for w, observed in words:
        share, c1, c2 = model.coefficients(w)
        pred = n * (float(share) + float(c1) * mean_ll)
        with_c2 = None if c2 is None else n * math.fsum(
            [float(share), float(c1) * mean_ll, c2 * mean_il])
        asym1, asym2, refined = cumulative[w]
        rows.append({"word": list(w), "observed": observed,
                     "uniform_share": str(share), "c1_share": str(c1),
                     "predicted_first_order": round(pred, 3),
                     "observed_minus_predicted": round(observed - pred, 3),
                     "c2_share": c2,
                     "predicted_with_c2": rnd(with_c2),
                     "observed_minus_predicted_with_c2": diff(observed, with_c2),
                     "asymptotic_first_order": rnd(asym1),
                     "observed_minus_asymptotic_first_order": diff(observed, asym1),
                     "asymptotic_with_c2": rnd(asym2),
                     "observed_minus_asymptotic_with_c2": diff(observed, asym2),
                     "refined_integral": rnd(refined),
                     "observed_minus_refined_integral": diff(observed, refined)})
    return rows


def run_words(lab, lo, hi, args, length):
    counts, n, (ll, il) = word_counts(lab, lo, hi, length, args.segment_size, args.whole)
    keys = list(itertools.product(lab.labels, repeat=length))
    words = [(w, counts[w]) for w in keys]
    cumulative = args.model.range_predictions(keys, lo, hi)
    ll_sum, il_sum = ll.value(), il.value()
    return {"tuples": n, "loglog_over_log_sum": ll_sum,
            "mean_loglog_over_log": ll_sum / n if n else None,
            "inverse_log_sum": il_sum,
            "mean_inverse_log": il_sum / n if n else None,
            "words": predictions(args.model, words, n, ll_sum, il_sum, cumulative),
            "_exact": (ll, il, cumulative)}


def run_runs(lab, lo, hi, args, first_index=0):
    hist = {x: Counter() for x in lab.labels}
    longest = {x: None for x in lab.labels}
    before = previous_prime(lo, lambda p: lab.label_of(p) is not None, args.segment_size)
    prev_label = lab.label_of(before) if before is not None else None
    cur, cur_start, cur_end, cur_len, counted = None, None, None, 0, False

    modulus = args.start_index_mod
    records = {}
    range_primes = 0
    start_index = first_index
    predecessor = before
    previous = before

    def close(next_prime):
        if counted:
            hist[cur][cur_len] += 1
            best = longest[cur]
            if best is None or cur_len > best["length"]:
                longest[cur] = {"length": cur_len, "first_prime": cur_start,
                                "last_prime": cur_end}

            if modulus and start_index > 0:
                key = (start_index % modulus, cur)
                old = records.get(key)
                if old is None or cur_len > old["length"]:
                    records[key] = dict(phase=key[0], label=cur, length=cur_len,
                                        start_index=start_index, preceding_index=start_index - 1,
                                        next_change_index=start_index + cur_len,
                                        preceding_prime=predecessor, first_prime=cur_start,
                                        last_prime=cur_end, next_prime=next_prime)

    for index, (p, x) in enumerate(labelled_primes(lab, lo, args.segment_size), first_index):
        range_primes += p < hi
        if x == cur:
            cur_len += 1
            cur_end = p
            previous = p
            continue
        if cur is not None:
            close(p)
        if p >= hi:
            break
        # A run belongs to this range iff its first prime does; the run at lo began
        # earlier when the previous labelled prime carries the same label.
        counted = not (cur is None and x == prev_label)
        start_index, predecessor, previous = index, previous, p
        cur, cur_start, cur_end, cur_len = x, p, p, 1
    result = {"histogram": {x: {str(k): v for k, v in sorted(hist[x].items())}
                          for x in lab.labels},
            "runs": {x: sum(hist[x].values()) for x in lab.labels},
            "longest": longest}
    if modulus:
        result["phase_records"] = [records[key] for key in sorted(records)]
        result["odd_primes_in_range"] = range_primes
    return result


def run_errors(lab, lo, hi, args):
    """Counts of the bins floor(2^k E_N) over the samples of the range (see the docstring);
    bin i is the k-bit word of the next k labels, with label "1" read as 0 and "3" as 1."""
    k = args.length
    counts, n, _ = word_counts(lab, lo, hi, k, args.segment_size, args.whole, weights=False)
    bit = {"1": "0", "3": "1"}
    hist = Counter()
    for w, c in counts.items():
        hist[int("".join(bit[x] for x in w), 2)] += c
    return {"samples": n, "bins": [[i, hist[i]] for i in range(2 ** k)]}


# ---------------------------------------------------------------------------------------
# Totals over disjoint ranges
# ---------------------------------------------------------------------------------------


def add_counters(dicts):
    out = Counter()
    for d in dicts:
        out.update(d)
    return out


def total_block(command, lab, results, args):
    if command == "count":
        return {"primes": sum(r["primes"] for r in results),
                "ramified": sum(r["ramified"] for r in results),
                "counts": {x: sum(r["counts"][x] for r in results) for x in lab.labels}}
    if command in ("transitions", "words"):
        n = sum(r["tuples"] for r in results)
        ll, il = ExactSum(), ExactSum()
        for r in results:
            ll.merge(r["_exact"][0])
            il.merge(r["_exact"][1])
        ll_sum, il_sum = ll.value(), il.value()
        obs = add_counters({tuple(w["word"]): w["observed"] for w in r["words"]}
                           for r in results)
        keys = list(itertools.product(lab.labels, repeat=args.length))
        words = [(w, obs[w]) for w in keys]

        def add(values):
            return None if any(v is None for v in values) else math.fsum(values)

        cumulative = {w: tuple(add([r["_exact"][2][w][i] for r in results])
                               for i in range(3)) for w in keys}
        return {"tuples": n, "loglog_over_log_sum": ll_sum,
                "mean_loglog_over_log": ll_sum / n if n else None,
                "inverse_log_sum": il_sum,
                "mean_inverse_log": il_sum / n if n else None,
                "words": predictions(args.model, words, n, ll_sum, il_sum, cumulative)}
    if command == "runs":
        longest = {}
        for x in lab.labels:
            cands = [r["longest"][x] for r in results if r["longest"][x] is not None]
            longest[x] = max(cands, key=lambda c: (c["length"], -c["first_prime"]),
                             default=None)
        hist = {x: dict(sorted(add_counters(r["histogram"][x] for r in results).items(),
                               key=lambda kv: int(kv[0])))
                for x in lab.labels}
        result = {"histogram": hist,
                "runs": {x: sum(r["runs"][x] for r in results) for x in lab.labels},
                "longest": longest}
        if args.start_index_mod:
            records = {}
            for r in results:
                for rec in r["phase_records"]:
                    key = (rec["phase"], rec["label"])
                    if key not in records or rec["length"] > records[key]["length"]:
                        records[key] = rec
            result["phase_records"] = [records[key] for key in sorted(records)]
            result["odd_primes_in_range"] = sum(r["odd_primes_in_range"] for r in results)
        return result
    if command == "errors":
        hist = add_counters(dict(r["bins"]) for r in results)
        return {"samples": sum(r["samples"] for r in results),
                "bins": [[i, hist[i]] for i in range(2 ** args.length)]}
    raise AssertionError(command)


# ---------------------------------------------------------------------------------------
# The predict subcommand
# ---------------------------------------------------------------------------------------


def run_predict(lab, model, cutoffs):
    keys = list(itertools.product(lab.labels, repeat=model.length))
    consts = model.constants
    pairs = [{"pair": [a, b], "c1": str(consts.c1[a, b]), "c2": consts.c2[a, b],
              "epsilon": str(consts.eps[a, b])}
             for a, b in itertools.product(consts.units, repeat=2)]
    blocks = []
    for x in cutoffs:
        cumulative = model.range_predictions(keys, 0, x)
        lix = li(x)
        rows = []
        for w in keys:
            share, c1, c2 = model.coefficients(w)
            asym1, asym2, refined = cumulative[w]
            rows.append({"word": list(w), "uniform_share": str(share), "c1_share": str(c1),
                         "c2_share": c2, "uniform": lix * float(share),
                         "asymptotic_first_order": asym1, "asymptotic_with_c2": asym2,
                         "refined_integral": refined})
        blocks.append({"x": x, "li": lix, "words": rows})
    return {"pairs": pairs, "cutoffs": blocks,
            "refined_lower_limit": consts.lower_limit() if model.has_refined else None,
            "s0c": consts.s0c, "max_discarded_imaginary": consts.max_imaginary,
            "euler_limit": consts.euler_limit}


# ---------------------------------------------------------------------------------------
# Text output
# ---------------------------------------------------------------------------------------


def fmt(x, spec=".1f", signed=False):
    if x is None:
        return "n/a"
    return format(x, ("+" if signed else "") + spec)


def print_block(command, lab, block, args):
    if command == "count":
        print(f"primes: {block['primes']} (ramified, dividing {lab.q}: {block['ramified']})\n")
        print("| label | residues | primes |")
        print("|---|---|---|")
        for x in lab.labels:
            res = ",".join(map(str, lab.classes[x]))
            print(f"| {x} | {res} | {block['counts'][x]} |")
    elif command in ("transitions", "words"):
        mean_l = block["mean_loglog_over_log"]
        ml = f"{mean_l:.6f}" if mean_l is not None else "n/a"
        mi = block["mean_inverse_log"]
        print(f"{block['tuples']} consecutive {args.length}-tuples; mean loglog p / log p "
              f"over first primes = {ml}; mean 1 / log p = {fmt(mi, '.6f')}\n")
        if command == "transitions":
            obs = {tuple(w["word"]): w["observed"] for w in block["words"]}
            print("Observed counts (row = label of p, column = label of the next prime):\n")
            print("| from \\ to | " + " | ".join(lab.labels) + " |")
            print("|---|" + "---|" * len(lab.labels))
            for a in lab.labels:
                print(f"| {a} | " + " | ".join(str(obs[(a, b)]) for b in lab.labels) + " |")
            print()
        print("| word | observed | share | c1 share | LO-S first order | observed - LO-S |")
        print("|---|---|---|---|---|---|")
        for w in block["words"][:MAX_WORDS_SHOWN]:
            print(f"| {' '.join(w['word'])} | {w['observed']} | {w['uniform_share']} | "
                  f"{w['c1_share']} | {w['predicted_first_order']:.1f} | "
                  f"{w['observed_minus_predicted']:+.1f} |")
        print("\n| word | observed | c2 share | LO-S with c2 | observed - with c2 | "
              "asymptotic c1+c2 | observed - asymptotic | refined (2.16) | "
              "observed - refined |")
        print("|---|---|---|---|---|---|---|---|---|")
        for w in block["words"][:MAX_WORDS_SHOWN]:
            print(f"| {' '.join(w['word'])} | {w['observed']} | {fmt(w['c2_share'], '.6f')} | "
                  f"{fmt(w['predicted_with_c2'])} | "
                  f"{fmt(w['observed_minus_predicted_with_c2'], signed=True)} | "
                  f"{fmt(w['asymptotic_with_c2'])} | "
                  f"{fmt(w['observed_minus_asymptotic_with_c2'], signed=True)} | "
                  f"{fmt(w['refined_integral'])} | "
                  f"{fmt(w['observed_minus_refined_integral'], signed=True)} |")
        if len(block["words"]) > MAX_WORDS_SHOWN:
            print(f"\n({len(block['words']) - MAX_WORDS_SHOWN} more words in --json output)")
    elif command == "runs":
        print("| label | maximal runs | longest | first prime | last prime |")
        print("|---|---|---|---|---|")
        for x in lab.labels:
            b = block["longest"][x]
            if b is None:
                print(f"| {x} | 0 | - | - | - |")
            else:
                print(f"| {x} | {block['runs'][x]} | {b['length']} | {b['first_prime']} | "
                      f"{b['last_prime']} |")
        lengths = sorted({int(k) for x in lab.labels for k in block["histogram"][x]})
        print("\nRun length histogram:\n")
        print("| length | " + " | ".join(lab.labels) + " |")
        print("|---|" + "---|" * len(lab.labels))
        for k in lengths:
            print(f"| {k} | " + " | ".join(str(block["histogram"][x].get(str(k), 0))
                                           for x in lab.labels) + " |")
        if args.start_index_mod:
            print("\n| start phase | label | length | preceding index | start index | next change index |")
            print("|---|---|---|---|---|---|")
            for r in block["phase_records"]:
                print(f"| {r['phase']} | {r['label']} | {r['length']} | {r['preceding_index']} | "
                      f"{r['start_index']} | {r['next_change_index']} |")
    elif command == "errors":
        k = args.length
        print(f"{block['samples']} samples E_N; bin i is [i/2^{k}, (i+1)/2^{k})\n")
        print("| i | next bits | samples |")
        print("|---|---|---|")
        for i, c in block["bins"][:MAX_WORDS_SHOWN]:
            print(f"| {i} | {i:0{k}b} | {c} |")
        if len(block["bins"]) > MAX_WORDS_SHOWN:
            print(f"\n({len(block['bins']) - MAX_WORDS_SHOWN} more bins in --json output)")


def print_predict(out):
    print("Residue pairs (a, b): constants of the Main Conjecture\n")
    print("| a | b | c1 | c2 | eps |")
    print("|---|---|---|---|---|")
    for p in out["pairs"]:
        print(f"| {p['pair'][0]} | {p['pair'][1]} | {p['c1']} | {p['c2']:.9f} | "
              f"{p['epsilon']} |")
    print()
    for blk in out["cutoffs"]:
        print(f"### x = {blk['x']}  (li(x) = {blk['li']:.3f})\n")
        print("| word | share | c1 share | c2 share | li(x) share | asymptotic c1 | "
              "asymptotic c1+c2 | refined (2.16) |")
        print("|---|---|---|---|---|---|---|---|")
        for w in blk["words"][:MAX_WORDS_SHOWN]:
            print(f"| {' '.join(w['word'])} | {w['uniform_share']} | {w['c1_share']} | "
                  f"{w['c2_share']:.6f} | {w['uniform']:.1f} | "
                  f"{w['asymptotic_first_order']:.1f} | {w['asymptotic_with_c2']:.1f} | "
                  f"{fmt(w['refined_integral'])} |")
        if len(blk["words"]) > MAX_WORDS_SHOWN:
            print(f"\n({len(blk['words']) - MAX_WORDS_SHOWN} more words in --json output)")
        print()


NOTE = ("LO-S = Lemke Oliver-Soundararajan Main Conjecture (PNAS 2016, arXiv:1603.03720), "
        "aggregated over the residues in each label. LO-S first order is normalised to the "
        "observed number of tuples N: N * (share + c1 share * mean loglog p / log p); its "
        "c2 term is omitted. LO-S with c2 adds N * c2 share * mean 1 / log p. Asymptotic "
        "c1+c2 is the difference F(HI) - F(LO) of the conjectured counts li(x) (share + "
        "c1 share loglog x / log x + c2 share / log x), and refined (2.16) is the paper's "
        "integral heuristic (pairs only, q <= 32). All are conjectural, none is proved.")

PREDICT_NOTE = ("Counts of r-tuples of consecutive primes coprime to q with first prime "
                "<= x, predicted by the Lemke Oliver-Soundararajan Main Conjecture "
                "(asymptotic, with and without the c2 term) and, for pairs with q <= 32, "
                "by the integral (2.16) of arXiv:1603.03720. Conjectural, not proved.")

ERRORS_NOTE = ("E_N = 2^N (rho - S_N), where S_N = sum_{j<=N} b_j 2^-j and b_j = 1 iff the "
               "j-th odd prime is 3 mod 4. Sample E_N belongs to the range holding its "
               "starting prime, the (N+1)-th odd prime (N = number of odd primes below it). "
               "Bin i is the half-open interval [i/2^k, (i+1)/2^k); floor(2^k E_N) = i "
               "exactly when the next k bits b_(N+1)..b_(N+k), read in binary, equal i.")


# ---------------------------------------------------------------------------------------
# Command line
# ---------------------------------------------------------------------------------------


def parse_number(text):
    """A non-negative integer written as 123, 1_000, 1e6, 10^6 or a product such as 2*10^6."""
    s = text.replace("_", "").strip()
    value = 1
    for factor in s.split("*"):
        m = re.fullmatch(r"(\d+)(?:(e|\^)(\d+))?", factor.strip())
        if not m:
            raise argparse.ArgumentTypeError(f"not a non-negative integer: {text!r}")
        base, op, exp = m.groups()
        if exp is not None and int(exp) > 30:
            raise argparse.ArgumentTypeError(f"exponent too large: {text!r}")
        if op == "e":
            value *= int(base) * 10 ** int(exp)
        elif op == "^":
            value *= int(base) ** int(exp)
        else:
            value *= int(base)
    return value


def parse_range(text):
    if text.count(":") != 1:
        raise argparse.ArgumentTypeError(f"expected LO:HI, got {text!r}")
    lo, hi = (parse_number(t) for t in text.split(":"))
    if not lo < hi:
        raise argparse.ArgumentTypeError(f"empty range {text!r}: need LO < HI")
    if hi > MAX_BOUND:
        raise argparse.ArgumentTypeError(f"range end {hi} exceeds {MAX_BOUND}")
    return lo, hi


def parse_cutoff(text):
    x = parse_number(text)
    if not 100 <= x <= MAX_CUTOFF:
        raise argparse.ArgumentTypeError(f"cutoff {x} outside [100, {MAX_CUTOFF}]")
    return x


def build_parser():
    ap = argparse.ArgumentParser(
        prog="consecutive_primes.py",
        description="Residue patterns of consecutive primes over disjoint ranges.",
        epilog="See the module docstring for definitions and the LO-S normalisation.")
    sub = ap.add_subparsers(dest="command", required=True)
    base = argparse.ArgumentParser(add_help=False)
    base.add_argument("--mod", type=int, default=4, help="modulus q (default 4)")
    group = base.add_mutually_exclusive_group()
    group.add_argument("--classes", default="residue",
                       choices=["residue", "quadratic", "quartic", "quartic-residue"])
    group.add_argument("--partition", help='explicit partition of the units, e.g. "1,4|2,3"')
    base.add_argument("--json", action="store_true", help="print one JSON object")
    base.add_argument("--euler-limit", type=int, default=EULER_LIMIT, help=argparse.SUPPRESS)
    common = argparse.ArgumentParser(add_help=False, parents=[base])
    common.add_argument("--range", dest="ranges", action="append", type=parse_range,
                        metavar="LO:HI", help="half-open range [LO, HI); repeatable, "
                        "ranges must be disjoint (default 0:10^6)")
    common.add_argument("--segment-size", type=int, default=DEFAULT_SEGMENT,
                        help=argparse.SUPPRESS)
    sub.add_parser("count", parents=[common], help="primes per label class")
    tuples = argparse.ArgumentParser(add_help=False)
    tuples.add_argument("--whole", action="store_true",
                        help="count only tuples whose primes all lie in the range "
                        "(default: tuples whose first prime does)")
    sub.add_parser("transitions", parents=[common, tuples], help="consecutive label pairs")
    w = sub.add_parser("words", parents=[common, tuples], help="label words of a given length")
    w.add_argument("--length", type=int, default=3, help="word length (default 3)")
    runs = sub.add_parser("runs", parents=[common], help="maximal runs of equal labels")
    runs.add_argument("--start-index-mod", type=int, metavar="K",
                      help="record longest genuine runs by zero-based odd-prime index modulo K (q=4)")
    e = sub.add_parser("errors", parents=[common, tuples],
                       help="histogram of the normalised errors 2^N (rho - S_N); q = 4 only")
    e.add_argument("--bits", dest="length", type=int, default=1, metavar="K",
                   help="bins of width 2^-K, 1 <= K <= 16 (default 1)")
    pr = sub.add_parser("predict", parents=[base],
                        help="LO-S constants and predicted counts at cutoffs (no sieving)")
    pr.add_argument("--at", dest="cutoffs", action="append", type=parse_cutoff,
                    metavar="X", help="cutoff x: count tuples with first prime <= x; "
                    "repeatable (default 10^9)")
    pr.add_argument("--length", type=int, default=2, help="word length (default 2)")
    return ap


def main(argv=None):
    ap = build_parser()
    args = ap.parse_args(argv)
    if args.mod < 2:
        ap.error("--mod must be at least 2")
    if args.mod > 10 ** 6:
        ap.error("--mod must be at most 10^6")
    if args.command != "predict" and args.segment_size < 1:
        ap.error("--segment-size must be positive")
    if not 1 << 10 <= args.euler_limit <= 1 << 26:
        ap.error("--euler-limit must be between 2^10 and 2^26")
    try:
        lab = make_labelling(args.mod, args.classes, args.partition)
    except ValueError as exc:
        ap.error(str(exc))
    if args.command == "transitions":
        args.length = 2
    if args.command in ("words", "predict") and not 1 <= args.length <= MAX_WORD_LENGTH:
        ap.error(f"--length must be between 1 and {MAX_WORD_LENGTH}")
    if (args.command in ("transitions", "words", "predict")
            and len(lab.labels) ** args.length > 10 ** 6):
        ap.error("too many label words; lower --length or use fewer classes")

    if args.command == "predict":
        if lab.q > C2_MAX_MOD:
            ap.error(f"predict needs --mod at most {C2_MAX_MOD}")
        model = LOSModel(lab, args.length, args.euler_limit)
        out = run_predict(lab, model, sorted(set(args.cutoffs or [10 ** 9])))
        if args.json:
            print(json.dumps({"command": "predict", "modulus": lab.q, "labelling": lab.name,
                              "labels": lab.labels, "classes": lab.classes,
                              "length": args.length, "prediction_note": PREDICT_NOTE,
                              **out}, indent=1))
            return 0
        print(f"## predict: q = {lab.q}, labelling {lab.name}, length {args.length}\n")
        print("Classes: " + "; ".join(f"{x} = {{{','.join(map(str, lab.classes[x]))}}}"
                                      for x in lab.labels) + "\n")
        print(PREDICT_NOTE + "\n")
        print_predict(out)
        return 0

    ranges = sorted(args.ranges or [(0, 10 ** 6)])
    for (_, h1), (l2, _) in zip(ranges, ranges[1:]):
        if l2 < h1:
            ap.error("ranges overlap; give disjoint ranges")
    if args.command == "errors":
        if lab.q != 4 or args.partition is not None or args.classes != "residue":
            ap.error("errors is defined for rho only: --mod 4 with residue classes")
        if not 1 <= args.length <= 16:
            ap.error("--bits must be between 1 and 16")
    if args.command in ("transitions", "words"):
        args.model = LOSModel(lab, args.length, args.euler_limit)

    runner = {"count": run_count, "runs": run_runs, "errors": run_errors,
              "transitions": lambda *a: run_words(*a, 2),
              "words": lambda *a: run_words(*a, args.length)}[args.command]
    phase_mode = args.command == "runs" and args.start_index_mod is not None
    if phase_mode and (args.start_index_mod < 1 or lab.q != 4 or args.partition is not None
                       or args.classes != "residue"):
        ap.error("--start-index-mod requires positive K and --mod 4 with residue classes")
    results = []
    index, previous_hi = 0, 3
    for lo, hi in ranges:
        if phase_mode:
            index += sum(1 for _ in primes_from(max(3, previous_hi), lo, args.segment_size))
            block = run_runs(lab, lo, hi, args, index)
            index += block["odd_primes_in_range"]
            previous_hi = hi
        else:
            block = runner(lab, lo, hi, args)
        results.append({"lo": lo, "hi": hi, **block})
    total = total_block(args.command, lab, results, args)
    for r in results:
        r.pop("_exact", None)

    if args.json:
        out = {"command": args.command, "modulus": lab.q, "labelling": lab.name,
               "labels": lab.labels, "classes": lab.classes, "ranges": results,
               "total": total}
        if phase_mode:
            out["start_index_mod"] = args.start_index_mod
        if args.command in ("transitions", "words", "errors"):
            out["whole"] = args.whole
        if args.command in ("transitions", "words"):
            out["length"] = args.length
            out["prediction_note"] = NOTE
            out["refined_lower_limit"] = (args.model.constants.lower_limit()
                                          if args.model.has_refined else None)
        if args.command == "errors":
            out["bits"] = args.length
            out["denominator"] = 2 ** args.length
            out["convention"] = ERRORS_NOTE
        print(json.dumps(out, indent=1))
        return 0

    print(f"## {args.command}: q = {lab.q}, labelling {lab.name}\n")
    print("Classes: " + "; ".join(f"{x} = {{{','.join(map(str, lab.classes[x]))}}}"
                                  for x in lab.labels) + "\n")
    if args.command in ("transitions", "words"):
        print(NOTE + "\n")
    if args.command == "errors":
        print(ERRORS_NOTE + "\n")
    if args.command in ("transitions", "words", "errors"):
        print("Tuples counted: " + ("all primes in the range" if args.whole
                                    else "first prime in the range") + "\n")
    for r in results:
        print(f"### Range [{r['lo']}, {r['hi']})\n")
        print_block(args.command, lab, r, args)
        print()
    if len(results) > 1:
        print(f"### Total over {len(results)} disjoint ranges\n")
        print_block(args.command, lab, total, args)
        print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
