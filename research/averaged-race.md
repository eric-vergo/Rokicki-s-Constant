# Binary normality and the average squared lead of two copies

Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra).

For the actual primes a **one-sided estimate for ordinary squared leads is
equivalent to binary normality of ρ**. The estimate itself is open. The
[Lean statement](AveragedRaceTargets.lean) and
[proof](AveragedRace.lean) include the unmarked estimate needed for the
converse. This version of the [short prime race](marked-prime-moments.md#the-short-prime-race)
uses an average over two copies of a finite set of offsets.

## The estimate

Let $p_0=3,p_1=5,\ldots$ and let $σ_m$ be $+1$ on residue one,
$-1$ on residue three modulo four. For a finite nonempty set
$J⊂\mathbb N$ put $z_m=\prod_{u∈J}σ_{m+u}$. Choose $D>\max J$ and
write $f_{ij}(m)=z_{m+Di}z_{m+Dj}$. The two copies are disjoint
when $i≠j$. Only the anchors $p_m$ are cut off. The marks may use
primes after $p_{N-1}$.

For positive integers $B,N,M$, put $H=B(⌊\log_2 N⌋+1)$. Form
$$
 A_{M,N}=\frac1{M^2 HN}\sum_{0≤i,j<M}\sum_{m<n<N}
 (H-p_n+p_m)_+ f_{ij}(m)f_{ij}(n).
$$
Include all ordered pairs of shifts, even $i=j$. For each $i,j$ sum
the squared lead of $f_{ij}$ on $(x-H,x]$ over all integer $x$, with
support restricted to the first $N$ odd primes. The average of these
energies divided by $HN$ is exactly $1+2A_{M,N}$. Indeed each anchor
belongs to $H$ translates and each pair to its overlap length.

The equivalent condition is that for **every** such $J$ there are
**arbitrarily large fixed** $B$, each with some fixed $D>\max J$, for which
$$
  \limsup_{M→∞}\limsup_{N→∞} A_{M,N} ≤ 0 .
$$
In the Lean version, for every $ε>0$ and every sufficiently large $M$,
the estimate $A_{M,N}≤ε$ holds for all sufficiently large $N$.
The cutoff in $N$ may depend on $M$. No uniform rate is required.
The marking size is unbounded across the tests. For $J=\{0\}$ the
first two factors at $i=0,j=1,D=1$ multiply to the sign of a single
prime gap. That one test alone does not cover all the markings.

## From the estimate to normality

Expanding the square gives the [finite identity](DuplicateRaceSquare.lean)
$$
 A_{M,N}=\frac1N\sum_{d=1}^{N-1}\sum_{m<N-d}
 \left(1-\frac{p_{m+d}-p_m}{H}\right)_+
 \left(\frac1M\sum_{i<M}z_{m+Di}z_{m+d+Di}\right)^2 .
$$
All terms are nonnegative. The physical weight stays fixed while
$i,j$ vary. One cannot simply reindex the anchoring primes when
the weights depend on their gaps.

Keep $d=1$. Removing its weight and restoring the final start costs
at most $p_N/(HN)+1/N≤32/B+1/N$ eventually, by telescoping.
The square of the unweighted mean is bounded by the mean square.
Each shift $Di$ changes the ordinary mean by at most $2Di/N$.
Consequently
$$
 \left|\frac1N\sum_{m<N} z_m z_{m+1}\right|
 ≤ \sqrt{A_{M,N}+32/B+1/N}+D(M-1)/N
$$
eventually. Take $N$ large with $M$ fixed, then $M$ large, then let $B$
grow along the admissible multiples. This forces the left side to
zero. The [Lean transfer](DuplicateRaceTransfer.lean) uses the same
mean-square argument.

The product $z_m z_{m+1}$ is the product over $J$ of signs of
adjacent differences of the prime bits. For any binary sequence,
vanishing means of every nonempty finite sign product characterize
normality. Expand each word indicator into products by multiplying
the factors $(1±σ)/2$. Conversely a uniform word gives mean zero
on each nonempty product by flipping one marked bit.
[Sign-product proof](DampedRaceWalsh.lean)
The [gap-normality equivalence](GapWordNormality.lean#L406-L411)
then gives normality of the original digits, and hence of ρ.

## From normality to the estimate

Fix **any** $B≥1$ and $D>\max J$. At fixed $d≥1$ the product
$z_m z_{m+d}$ corresponds to the symmetric difference
$I=J\mathbin{\triangle}(J+d)$, since a repeated sign squares to one.
The maximal element of $J+d$ shows $I$ is nonempty. Similarly any
two distinct translates of $I$ have nonempty symmetric difference,
even when they overlap. Under normality the unweighted squared mean
in the finite identity therefore has [limiting average](AveragedRace.lean)
$1/M$ over starts at each fixed lag. Dropping the physical weight now
gives an **upper** bound. Lags through $T$ cost at most $2T/M$
eventually at fixed $T,M$.

The remaining lags cost at most $C_B/T$ uniformly in $T≥1$ for
all sufficiently large $N$. For each pair with $d>T$ and gap at most
$H$, the $d-1≥T$ interior primes furnish distinct triples.
With $X=p_N$, count ordered offsets $0<h<k≤H$ from the first prime.
The [uniform prime-triple sieve](PrimeTripleUniform.lean) costs
$CX/(\log X)^3$ times a product of three divisor sums.
Their [sum over these offsets](PrimeTripleLoss.lean) is at most
$A H^2$. Thus the number of pairs in question is at most
$CAXH^2/(T(\log X)^3)$. The elementary prime bound above and
$X≥N$ give $O(B^2N/T)$, as required after dividing by $N$.
[Lag-tail injection and bound](AveragedRaceTail.lean)

Choosing $T$ first by tolerance and then $M$ gives the result.
No assumption of independence between the prime signs and the physical
gaps enters either direction.

## What an analytic proof would need

A stronger sufficient input requires, separately for each fixed
$i≠j$, a limiting upper bound of one on the corresponding normalized
energy. The diagonal $i=j$ uses the constant sign one, whose
normalized energy is bounded for fixed $B$ by the
[uniform prime-pair sieve](DuplicateRacePhysical.lean). Its contribution
is $O_B(1/M)$. This individual input is not asserted to follow from
normality. For the averaged version that diagonal is already included.

The [half lower bound](prime-race-lower-bound.md) concerns the
unshifted one-prime sign and has the opposite direction. The
[marked selection criterion](marked-prime-moments.md#the-signed-input)
tests arbitrary fixed numbers of selected primes without requiring
consecutiveness between selections. Here the probes themselves use
prescribed index offsets. Consequently the variance estimate above
does not follow from the size of an unmarked tuple count. For example,
keep all physical primes and set the signs to $+1$ throughout.
Every unmarked count is unchanged and $A_{M,N}$ is at least
$1-32/B-1/N$ eventually from lag one alone.
This example tests the logic of using only unmarked bounds.

## Exact checks

Use `python3 -I -B research/check-duplicate-race.py` for 240 tests
by integer translates, direct pairs, squared averages and independent
triple enumeration. For $N=4,H=10,M=3,D=1,J=\{0\}$, the anchor
primes are $3,5,7,11$. Marks extend through $17$. All nine energies
sum to $492$ with diagonal contribution $9·4·10=360$, giving
$A_{3,4}=11/60$. At $J=\{0,2\}$ and $D=3$ the corresponding total
is $556$ and the average is $49/180$. These finite widths can be
chosen independently of the asymptotic schedule.

Run `bash research/check-duplicate-race.sh` on the prepared Lean
4.36.0 pin to compile the dependencies and replay the race modules.

## Unit shifts and a growing number of copies

This paragraph is a deduction on paper. The formal statement chooses
$D>\max J$. Both directions of the averaged proof work at **fixed
$D=1$**, including overlapping copies, because the symmetric difference
of two different translates of a nonempty finite set is always
nonempty. The [fixed-lag Lean theorem](AveragedRace.lean#L33-L60)
already only asks $D>0$.

At $D=1$ one may also take $M=M(N)→∞$ with $M/N→0$.
The forward implication from small $A_{M,N}$ follows from the same
finite lag-one bound. Conversely fix $d>0$ and write
$u_m=z_m z_{m+d}$. Split the $M$ shifts into complete groups of
$K$ consecutive shifts and one remainder. By convexity the square
of their average is bounded by the weighted average of their group
mean squares. The remainder contributes at most $K/M$. Averaged over
$m<N$, each complete group's contribution before weighting differs
from the group starting at zero by at most $2M/N$, by shifting a
bounded sequence. The first group has limiting mean square $1/K$
under normality. Thus the upper limit is at most $1/K$ for every
fixed $K$. The same uniform triple estimate controls the remaining
large lags. See the [single-limit criterion](prime-xor.md) for a
finite statistic combining all the masks and widths.

## Damping by index lag

Here $H=(⌊\log_2 N⌋+1)^2$ and $z$ is a single marked product. Write
$$
 R_J(t,N)=\frac1{HN}\sum_{m<n<N}
  t^{n-m}(H-p_n+p_m)_+z_m z_n .
$$
Each of the following is separately equivalent to normality.

1. For every finite nonempty $J$, $R_J(1/3,N)→0$.
2. For every such $J$, $\liminf_N R_J(t,N)≥0$ at both $t=1/3$ and $t=-1/3$.
3. For every such $J$ some $D>\max J$ gives $\limsup_N R(t,N)≤0$
   at $t=1/3$ for the sign sequence $f_{ij}$ in place of $z$, separately
   for all $i≠j$.

[Targets](DampedRaceTargets.lean) · [Duplicate tests](DuplicateRaceTargets.lean) ·
[Equivalences](DampedRace.lean)

For any fixed positive lag $d$, the product $z_m z_{m+d}$ is a gap
sign product. Take the symmetric difference of $J,J+1,\ldots,J+d-1$
as its gap offsets. Multiplication telescopes and the smallest offset
survives. Removing the physical weight costs at most
$32d/(⌊\log_2 N⌋+1)+d/N$ eventually. Thus normality gives zero at
each fixed lag and the geometric tail gives cancellation at either
point. The same conclusion holds for each fixed duplicated sign with
distinct shifts by [multiplication of markings](DampedRaceProducts.lean).

For the converse in item 2, suppose every gap sign product has
limiting upper absolute mean at most $a$. Initially $a=1$ works.
The lags after the first contribute at most
$a\sum_{d≥2}3^{-d}=a/6$ in limiting upper absolute value, by
first bounding all sufficiently high lags trivially and then
passing to the limit at the finitely many remaining lags.
The two inequalities bound both signs of the lag-one mean by
$3a/6=a/2$ in the limit. Iterate. The
[tail bound](DampedRaceTail.lean) and [lag reduction](DampedRaceLag.lean)
use no uniform threshold over the marks.

For item 3 average over both copies. Identical shifts contribute
at most $1/(2M)$ by geometric summation. The remaining terms have
nonpositive upper limits. The lag-one square now carries an extra
factor $1/3$, which does not affect its vanishing. Item 1 implies
item 3 by treating the union of the two disjoint copies as one marking.

## Why boundedly many marked positions do not suffice

The following countermodel is a deduction on paper. For every fixed
positive integer $r$ there is a strictly increasing sequence of odd
integers $q_m$ with $p_m≤q_m≤p_m+2$ whose signs **are their actual
residues modulo four**. They pass even the individual upper tests
for every $1≤|J|≤r$, at every fixed $B≥1$ and every $D>\max J$.
Their binary stream is not normal. These are artificial integers,
with no assertion of primality.

First assign signs at the unmodified prime positions in independent
blocks of length $s=4r+1$. Choose each block uniformly among the
sign words of product one. Every proper subset of a block has
independent fair signs, by counting its completions. For $i≠j$
the duplicated mask $I=(J+Di)\mathbin{\triangle}(J+Dj)$ is nonempty.
At each fixed positive lag $d$, the product of the two duplicate
signs has nonempty offset set $I\mathbin{\triangle}(I+d)$ of size
at most $4r$. Its expectation is zero. A product of $s$ consecutive
signs, in contrast, has expectation one at block boundaries and
zero at the other starts, with mean tending to $1/s$.

Here are details justifying simultaneous empirical limits even with
the physical weights. For any fixed probe subtract the expectation
at each start. The resulting bounded variables at indices more than
a fixed distance $R$ apart depend on disjoint independent blocks.
One may take $R$ equal to the span of the probe plus $s$. Multiply by
any deterministic triangular weights in $[0,1]$ for sample size $N$.
The fourth moment of the sum over the first $N$ starts is $O_R(N^2)$.
Indeed in a sorted quadruple the first two and the last two indices
must each be at distance at most $R$, or the isolated endpoint gives
mean zero. There are at most $24N^2(R+1)^2$ ordered quadruples left.
For every fixed tolerance the probabilities of exceeding it after
division by $N$ thus have finite sum. The probability of any failures
after a cutoff is bounded by the tail of this sum. Taking all positive
rational tolerances and the countably many fixed probes therefore
gives a realization with all the stated limits. The nonzero length-$s$
product mean contradicts normality.

For the residue constraint, leave a prime untouched if either adjacent
gap is two. At every other prime add two precisely when its sign needs
to change. The new sequence is strictly increasing. The untouched
exceptional starts have density zero by the
[uniform pair bound](PrimePairUniform.lean) at shift two and
$p_N=O(N\log N)$. Changing signs there affects only $o(N)$ values of
each fixed probe. Each physical gap changes by at most two, so the
normalized triangular weights change by at most $2/H$ at every pair.
At fixed lag this preserves all limits. Lags above $T$ still have
absolute contribution $O_B(1/T)$ by applying the prime-triple count
to gaps at most $H+2≤(B+2)(⌊\log_2 N⌋+1)$. Hence the full individual
off-diagonal sums tend to zero. This shows why the unmarked sieve
bounds and any fixed cap on the number of offsets cannot by
themselves give the normality theorem.
