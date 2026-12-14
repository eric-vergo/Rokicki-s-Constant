# Mean test for Erdős problem 251

Authors: Eric Vergo, OpenAI Codex.

## Short gap test

Count **all primes from $p_0=2$**. Put $S=\sum_{n≥0}p_n/2^{n+1}$,
$g_n=p_{n+1}-p_n$ and $D=2^L$. The test uses only the gaps through
index $2N+L-2$ for starts $N≤n<2N$ and $L≥1$. For each fixed
positive integer $b$ compute
$$
 A_{n,L}=\sum_{j<L}2^{L-1-j}g_{n+j},\qquad
 R_b(n,L)=D-((bA_{n,L})\bmod D).
$$
The subtraction comes **after** reduction. A zero residue gives $D$.

**Open prime input.** For every $b≥1$, find $δ>0$ and a function
$L=L(N)=o(N)$ for which, at arbitrarily large $N$,
$$
 \sum_{N≤n<2N}R_b(n,L)>(1+δ)bN\log N.
$$
The target depth is $L≈(1+ε)\log_2\log N$ with $ε>0$, so
$D$ can be a power of the logarithm. Neither the test nor its scale
requires the digits of $S$. Each denominator may have its own sequence
of successful shells. This condition implies irrationality. It does
not follow from any fixed-depth prime pattern theorem in this project.

A [simultaneous test](gap-prediction.md#one-future-gap) groups the
same starts by the unmultiplied residue and charges for the very next
gap. A single shell can exclude every denominator through a cutoff
without redoing the sum for each multiplier.

## Exact obstruction and scale

Use the discounted tails $T_n=\sum_{j≥0}p_{n+j}/2^{j+1}$ and
$G_n=T_n-p_n$. They satisfy
$$
 2^n S∈T_n+ℤ,\qquad DG_n=A_{n,L}+G_{n+L},\qquad G_n=T_{n+1}-T_n>0 .
$$
For a rational candidate with reduced denominator $b$, $bG_n$
is integral. Thus $bG_{n+L}$ belongs to the class $-bA_{n,L}$ and is
strictly positive, giving
$$
 \sum_{N≤n<2N}R_b(n,L)≤b(T_{2N+L}-T_{N+L}).
$$
The same inequality holds whenever $bS$ is integral. The
[proof](GapCarryMean.lean) uses every terminal tail, avoiding any
assumption on the next gaps at rare congruence exits.

The right side is asymptotic to $bN\log N$ for $L=o(N)$. Indeed
$p_n∼n\log n$ by [inverting the prime number theorem](GapPrimeScale.lean).
In $T_n/(n\log n)$ each fixed summand converges to $2^{-j-1}$.
For large $n$ the summands are bounded by $(j+1)^2/2^j$ using
$p_{n+j}≤2(n+j)\log(n+j)$ and $\log(n+j)≤(1+j)\log n$.
[Dominated convergence](GapTailScale.lean) gives $T_n∼n\log n$.
[Transport to both endpoints](GapMeanScale.lean) proves the claimed
constant and hence the criterion.

## Binary orbit comparison

For clarity distinguish the **unknown** phase $x_n=\{2^n bS\}$,
its distance $t_n=\min(x_n,1-x_n)$ from an integer, and the **finite**
distance $c_n=\min(R_b,D-R_b)/D$. Let $u_n=bG_{n+L}/D$ and set
$E=\sum_{N≤n<2N}u_n=b(T_{2N+L}-T_{N+L})/D$. Then $R_b/D$ is the
unique representative of $u_n-x_n$ in $(0,1]$, even for rational $S$.
Taking distance to an integer gives
$$
 |c_n-t_n|≤u_n,\qquad
 \left|\sum c_n-\sum t_n\right|≤E .
$$
Consequently if $L=o(N)$ and $D/\log N→∞$, the centered means
differ by $o(1)$. This conclusion would be false in general for
replacing the positive representative directly by $1-x_n$ near zero.

Use terminating digits for dyadics. A switch between the first two
bits of $x_n$ occurs exactly for $x_n∈[1/4,3/4)$. Write $W$ for the
number of such switches in the shell, $C_q$ for the **finite** count
of $q\min(R_b,D-R_b)≥D$. These counts need not be equal.

* For $k≥1$ choose $η=2^{-k-3}$. A threshold mismatch at $1/4$
  costs at least $η$ in the error budget unless $|t_n-1/4|≤η$.
  A visit to this band places the next phase within $2η$ of $1/2$,
  and phases two through $k$ steps later within $2^kη≤1/8$ of
  an integer. Thus visits are separated by at least $k$ steps,
  giving $|W-C_4|≤1+N/k+2^{k+3}E$. Taking $N→∞$ first and then
  $k→∞$ yields $o(N)$ for the above depths. This error may exceed
  a sparse signal.
* At threshold $1/8$, a true switch missed by the finite test costs
  at least $1/8$. A hit with error below $1/16$ forces $t_n>1/16$,
  so the next four digits cannot all agree. At least one of starts
  $n,n+1,n+2$ is a switch. Thus $W≤C_8+8E$ and
  $C_8≤3W+16E+6$, allowing for the right endpoint.
* A positive upper switch density is equivalent to a positive upper
  mean of $t_n$. Each switch contributes at least $1/4$. Conversely,
  with no switch at $n,\ldots,n+k-1$ the first $k+1$ digits agree,
  giving $t_n≤2^{-k-1}$. At most $k(W+k)$ starts fail this test.

A positive upper density is more than necessary. The one-sided test
already works if $C_8>(8+δ)bN\log N/D$ infinitely often, using
$\sum R_b≥DC_8/8$. A sufficient condition on the unknown orbit is
$W>(8+δ)bN\log N/D$, since $\sum R_b/D≥\sum c_n≥W/4-E$.
At $D\asymp\log^A N$ for $A>1$, this permits a density tending to
zero. At much larger $D/(N\log N)→∞$, even a single switch on
arbitrarily late shells suffices. Irrationality gives infinitely
many switches for every $b$, so allowing those longer packets makes
the criterion equivalent to irrationality without addressing the
short-depth problem.

## Sparse edits and their cost

Compare two nonnegative integer gap streams g and h on the same shell
using the same multiplier b. Write $m$ for the number of **exact residue**
mismatches, and $e$ for the number of changed gaps on $[N,2N+L)$.

1. One edit affects at most $L$ starts, so $m≤Le$. In the reverse
   direction $A_{n+1,L}=2A_{n,L}-Dg_n+g_{n+L}$. At any two adjacent
   agreeing starts the terminal difference $b(g_{n+L}-h_{n+L})$ is a
   multiple of $D$. Thus at most $2m$ changed gaps in $[N+L,2N+L-1)$
   have $b|g_i-h_i|<D$ when $b>0$. Each bad start spoils at most two
   comparisons. Larger differences are separate exceptions. This uses
   full residues, since centering folds opposite signs together.
2. For centered distances $c_n(g)$ choose any nonnegative integers $K_i$
   with $b|g_i-h_i|≤2^{K_i}$. The [finite edit theorem](GapPacketEdit.lean)
   gives
   $$
   \sum_{N≤n<2N}|c_n(g)-c_n(h)|
   ≤ \sum_{N≤i<2N+L,\ g_i≠h_i}\min(L/2,K_i/2+1).
   $$
   Each changed term at offset j costs at most half a unit on the
   circle and at most $2^{K_i-j-1}$. After the first $K_i$ offsets
   the geometric tail contributes at most one. Thus a change in the
   mean of at least $δ$ with common bound $K$ requires
   $e(K/2+1)≥δN$ by the [actual prime application](GapPrimeEdit.lean).
3. For a [rational model](gap-sparse-model.md) of denominator b, the same
   endpoint argument as above gives a centered mean at most
   $(1+o(1))b\log N/D$. Its modified tails have the same leading term
   by dominated convergence since $x_n∼p_n$. If $L=o(N)$ and
   $D/\log N→∞$, a positive upper centered mean for the actual primes
   therefore forces $e=Ω_b(N/\log H(N))$ on successful shells, with
   the constant also depending on the positive lower bound. Indeed the
   one-sided displacements on the extended shell through its last
   endpoint are at most $H(4N)≤4H(N)$, so use
   $K=\lceil\log_2(4bH(N))\rceil$. The construction achieves the
   corresponding upper bound by covering the extended shell with two
   shells. This comparison is **conditional** on the unknown positive
   mean for that denominator and uses the chosen ceiling H.

The upper bound on edits is a vanishing proportion, yet one cannot use
it to transfer a logarithmic-depth obstruction to these models. Their
allowed edits may change many packets and the centered estimate can
still be of order N. A genuine prime-specific lower bound on the finite
test remains necessary for this route.

## Periodicity in density

Write $d_n$ for the first digit of $\{2^n S\}$. By periodicity in
density with period $t$ we mean that the proportion of indices with
$d_n≠d_{n+t}$ tends to zero. Vanishing proportions on $[N,2N)$
and on prefixes are equivalent by subdivision into dyadic shells
and a bounded initial remainder. This does not require agreement
with one global periodic word on a density-one set.

Suppose the mean orbit distance tends to zero for some $b$. Remove
its power of two by shifting the index a fixed number of places.
For odd $b>1$, let $t$ be the order of two modulo $b$ and for $b=1$
take $t=1$. Outside a density-zero exceptional set the phases of $S$
lie arbitrarily close to the $b$-grid. Every internal grid point is
fixed by the $t$-fold doubling map and avoids the digit boundary
$1/2$. Take sufficiently small fixed neighborhoods of all such
points. Within $2^{-t-1}$ of zero or one, using strict one-sided
neighborhoods, the two compared digits also agree. This proves
periodicity in density.

Conversely, $k$ consecutive matches of a fixed period $t$ put the
first $k+t$ digits on a periodic template. The phase lies within
$2^{-k-t}$ of the $(2^t-1)$-grid, allowing the all-ones template
at the endpoint one. For fixed $k$ the exceptional proportion tends
to zero, then let $k→∞$. Thus some denominator has mean distance
tending to zero. The reverse need not work with the originally
specified $b$. For instance $1/15$ has period four, the order of two
modulo five, yet multiplying by five gives $1/3$.

## Checks and scope

Run `python3 -I -B research/check-gap-mean.py`. The control sequence
starting at two with gaps $2,4,2,4,\ldots$ gives $S=14/3$, and gap
tails alternate between $8/3$ and $10/3$. At $n=1,L=3,b=3$ the zero
residue contributes eight. At every $L≥4$ the exact bound is attained.
Gaps $1,2,2,\ldots$ give $S=7/2$ and test the dyadic endpoint.

For the actual primes at $N=262144$ and $b=1$ the finite counts give

| Depth | Sum of positive residues | Mean $R/D$ | Mean $c_n$ |
|---:|---:|---:|---:|
| 5 | 4424766 | 0.527473 | 0.250016 |
| 10 | 134779690 | 0.502093 | 0.249844 |
| 17 | 17218587856 | 0.501127 | 0.249874 |

The enclosed mean orbit distance rounds to $0.249875$.
The script bounds $T_n$ backwards in units of $2^{-96}$ with at most
two units of uncertainty, using the [quadratic tail bound](GapTailWitness.lean)
at the far endpoint. Thus orbit uncertainty is at most $2b/2^{96}$
before decimal display. Each exclusion compares integers with an
upper enclosure of the actual right side. These finite checks do not
settle the open input.

Run `bash research/check-gap-mean.sh` on the prepared Lean 4.36 checkout.
It checks the [exact obstruction](GapCarryMean.lean),
[analytic transfer](GapMeanScale.lean), [orbit comparison](GapOrbit.lean),
[sparse](GapSparseSwitch.lean) and [same-threshold](GapTracking.lean)
switch estimates, [edit bounds](GapPrimeEdit.lean) and the
[coordinate results](gap-sparse-model.md#what-the-coordinates-recover).
Periodicity in density, the converse at long depths, the adjacent-packet
comparison and the asymptotic edit comparison are deductions on paper.
