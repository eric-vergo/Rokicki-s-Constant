# Frequencies across even exponents

Authors: Eric Vergo, OpenAI Codex.

First take the prime limit separately for each fixed exponent $b$ using
the [all-even law](even-square-laws.md), obtaining $M_b$. Then take the
ordinary frequency among $b=2,4,\ldots,2X$ as $X$ tends to infinity.
No joint limit in $X$ and the prime cutoff is used.

## How often the bias points down

Write $p_i$ for the odd primes starting at $p_0=3$, and
$D_n=2\prod_{i<n}p_i$. For $b=2m$, odd $m$ gives upward bias. For
even $m$, the first missing odd prime is $p_i$ precisely when
$D_i\mid m$ and $D_{i+1}\nmid m$. Consequently the frequency $A$ of
$M_b<1/2$ is

$$
A=\sum_{p_i≡1\bmod 4}\left(\frac1{D_i}-\frac1{D_{i+1}}\right)
=\frac2{15}+\frac2{5005}+\frac8{255255}+\frac2{462120945}+\cdots .
$$

Write $A_n$ for the terms with $i<n$. At most $\lfloor X/D_n\rfloor$
of the $X$ exponents remain undecided. Both prime classes occur beyond
every cutoff, so $0<A-A_n<1/D_n$. Through 41 the sum is
$4069781721952/30425026352721$ with error less than $1/304250263527210$.
Thus $A$ is about $0.1337642792736$.

The number $D_nA_n$ is an integer. Whenever $p_n≡3\pmod4$,
$0<D_n(A-A_n)<1/p_n$. Infinitely many positive numbers this small
cannot have a common denominator, so **$A$ is irrational**.
[Statement](external/EvenSquareFrequencyTargets.lean) ·
[Tails and irrationality](external/EvenSquareCantor.lean) ·
[Finite counts](external/EvenSquareCutoff.lean) ·
[Limit theorem](external/EvenSquareFrequency.lean).

## Reading the prime digits back

Set $C=1-2A$, $Q_n=D_n/2$, $u_n=\{Q_nC\}$ and
$d_n=[p_n≡3\pmod4]$. Then

$$
u_n=1-D_n(A-A_n),\qquad p_nu_n=(p_n-1)d_n+u_{n+1}.
$$

All $u_n$ lie strictly between zero and one. Therefore
$\lfloor p_nu_n\rfloor=(p_n-1)d_n$ and $|u_n-d_n|<1/p_n$.
The first three floors are $2,0,6$, recovering the digits 101.
The [prime digit mean](../RokickiConstantPNT/DigitDensity.lean) tends
to one half. For any continuous real-valued function $f$ on the real line,
the average of $f(u_n)$ tends to $(f(0)+f(1))/2$ by continuity at the
two endpoints and Cesàro averaging. [Orbit theorem](external/EvenSquareOrbit.lean).

## Every dyadic cell has positive frequency

At depth $k$, the open interval $(j/2^k,(j+1)/2^k)$ is exactly the
$k$-digit word for $j$ padded with leading zeros. Each $M_b$ is irrational.
Look at the first $N+k$ odd primes and count a match only if at least
$k$ tests survived. The event is periodic in $m$ with period $D_{N+k}$
because all divisibility questions, including parity, repeat. Denote the
proportion in one complete period by $L_{k,j,N}$.

If fewer than $k$ tests survived, at least one prime among
$p_N,\ldots,p_{N+k-1}$ divides $m$. This gives a uniform bound of
$k/p_N$ for the omitted fraction. Hence the frequency $\mu_{k,j}$
exists with $L_{k,j,N}≤\mu_{k,j}≤L_{k,j,N}+k/p_N$.
An exponent with the required prefix exists by the
[range theorem](external/EvenSquareRange.lean). Once a cutoff includes
its retained tests, one full residue class already certifies positive mass.
[Period](external/EvenSquarePeriod.lean) ·
[Bound](external/EvenSquareCellBounds.lean) ·
[Positive limiting frequencies](external/EvenSquareCells.lean).

## Finite checks

Run `python3 -I -B research/check-even-frequency.py`. Among the first
million even exponents, 133,764 give downward bias. The first missing
primes 5, 13 and 17 contribute 133,333, 399 and 32 respectively.
Exact interval arithmetic recovers 94 prime digits.

For a new prime $p$ each residue class modulo the old period lifts to
$p$ classes. Exactly one has $p\mid m$. The counter retains that prime
only if it represents the first shared class-three divisor for odd $m$.
The other $p-1$ lifts keep it automatically. This gives integer counts
without traversing the entire period. Direct enumeration over the period
510,510 gives identical counts for every word of lengths one through four.

After 32 primes the four depth-two lower bounds round to

| Word | Lower bound rounded to twelve places |
|---|---:|
| 00 | 0.002099999719 |
| 01 | 0.131664279555 |
| 10 | 0.674854812995 |
| 11 | 0.191380907731 |

The undecided fraction before rounding is exactly
$1956/72047817630210000485677936198920432067383702541010310$,
below $2.716·10^{-50}$.
This numerical bound comes from exact finite Chinese remainder counts
in the script. Lean proves the general $k/p_N$ bound and the limiting
theorems. The prepared offline entry point is
`python3 -I -B research/external/check-quartic.py --even-squares`.
