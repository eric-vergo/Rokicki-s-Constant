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

## What the fixed logarithmic scale tests

The [Lean comparison](GapLogScale.lean) and [equivalence](GapLogEquivalence.lean)
use the prime triple sieve. The elementary pair-sieve variant below
is on paper. Fix $b≥1$. Put
$$
 B=\frac D{b\log N},\qquad Q=\frac{\sum R_b(n,L)}{bN\log N},\qquad
 T=\frac{T_{2N+L}-T_{N+L}}{N\log N}.
$$
For every sufficiently large $N$, simultaneously for $0≤L≤N$ and
every integer $j≥1$, one has
$$
 \frac{BW}{4N}-T ≤ Q ≤
 T+B\left(\frac{j(W+1)}N+2^{-j}(1+24CA B)\right).                 \tag{1}
$$
Here $W$ counts switches of $bS$ on the shell, and $C,A$ are the
[uniform prime-pair constants](gap-intensity.md#why-the-weights-cannot-disappear-under-rationality).
The lower bound follows from the centered comparison above.
In the Lean version replace $24CA B\,2^{-j}$ in the parentheses
by $C'(B\,2^{-j})^2$ using the [quadratic tail bound](GapSmallTail.lean).
This permits $j=⌈(3/2)\log_2 B⌉+O_δ(1)$ for large $B$ in the
quantitative transition below.

For the upper bound write $η=2^{-j}$. At most $jW+j$ starts have a
switch among the next $j$ comparisons, including the current one.
Indeed each switch inside the shell affects at most $j$ starts, and
all switches beyond the right endpoint can affect only the last $j$
starts. Elsewhere $x_n≤η$ or $x_n≥1-η$. For $x_n≥1-η$ the number
$u_n+1-x_n$ is positive and at most $u_n+η$. For $x_n≤η$ and $u_n>η$
the number $u_n-x_n$ is positive and at most $u_n$. In either case
the positive representative $R_b/D$ is at most $u_n+η$.

At the remaining small tails $u_n≤η$, the first forward gap satisfies
$g_{n+L}≤2η B\log N$. Count all prime pairs with first prime below
$X=p_{3N}≤6N\log N$ and shift from 1 through $H=⌊2η B\log N⌋$.
This covers every such start since $n+L<3N$. The pair bound and
$\log X≥\log N$ give at most
$$
 \frac{CX}{\log^2 X}A(H+\sqrt H)≤24CAηBN
$$
starts, also when $H=0$. Charging at most one to each exceptional
start and summing the other bounds proves (1). The strict test
$u_n>η$ matters. For example $u_n=x_n=1/16$ gives representative one.

Consequently the following conditions are equivalent for a fixed $b$.

* The switch count has $\limsup W/N>0$.
* For some fixed $a>0$ and $δ>0$, at arbitrarily large $N$ the choice
  $L=⌈\log_2(a b\log N)⌉$ gives $Q>1+δ$.

The formal statement permits any $L$ with $a≤B≤2a$ instead
of prescribing rounding. Indeed for the displayed choice
$a≤B<2a$ and $T→1$. If $W/N≥ζ>0$ on a subsequence take
$a>8/ζ$ in the lower bound. Conversely if $W=o(N)$ take the upper
limit with $j$ fixed, then send $j$ to infinity. This direction
works for any bounded $B$. The threshold for $a$ bounds the scale
factor, which can depend on $b$. No distribution of these switches
is known here. Uniformity of $R_b/D$ on $[0,1]$ along such shells for
any $a>2$ already suffices by the raw mean, without a future count.

There is a quantitative transition. If $L=o(N)$, $B≥1$ and
$Q>1+δ$ on a subsequence, choose
$j=\max(1,⌈\log_2(4B(1+24CA B)/δ)⌉)$. For all late successes
$(W+1)/N≥δ/(2Bj)$. For growing $B$ this necessary switch frequency
differs from the sufficient scale $1/B$ by at most a logarithmic
factor, apart from the one boundary term. In particular at
$D\asymp\log^r N$, fixed $r>1$, the necessary frequency is
$\gg_{b,r,δ}1/(\log^{r-1} N\log\log N)$.

## The logarithmic factor can be attained by a sparse model

Here is a sharpness test on paper for the preceding comparison. It
concerns integer substitutes for the primes. Fix $r>1$, $b=1$ and
$L=⌈r\log_2\log N⌉$ for large $N$. Thus $B=2^L/\log N$ grows like
$\log^{r-1}N$ up to a factor two. A single
[sparse model](GapSparseModelTargets.lean#L35-L44) with modulus 4 can
have, on every sufficiently late dyadic shell $N=2^m$,
$$
 W/N\sim128/(B\log_2 B),\qquad Q≥16-o(1).
$$
Here $W$ uses the model sum $y$ and $Q$ uses its actual gaps. The
switch count is also $O(N/(B\log B))$ on all intervening shells
since each meets at most two dyadic shells at comparable scales.

For example $r=2$ gives $\log N≤B<2\log N$. In general
$B\log B=o(N)$ at each fixed $r>1$. Fix any initial prime prefix
and any diverging natural displacement allowance. The sparse theorem
first supplies a common ceiling $H$ below that allowance, edit
constant, cutoff and nondegenerate closed interval. Every $y$ in
that interval has a realization with these same bounds. Choose a
dyadic prefix whose entire binary cylinder lies in the interval. Fill the
rest with zeros except for the following ones at bit positions $e+1$,
numbering fractional bits from one. Work separately on each late
dyadic shell. Set
$$
 J=⌊(\log_2 B)/2⌋,\qquad d=⌊B\log_2 B/64⌋.
$$
Eventually $1≤J<d=o(N)$. A candidate location $N+J≤e<2N-1$ has
one precursor $n=e-j$ for each $1≤j≤J$. Call that precursor good
when the **prime** tail $G_{n+L}≤\sqrt B\log N/8$. Since the sum
of these tails over all starts in the shell is asymptotic to
$N\log N$, only $o(N)$ starts are bad. For each $j$ there are thus
$(1-o(1))N$ good locations, uniformly in $j$. Among the $d$
residue classes of $e$ choose one maximizing the number of good
pairs $(e,j)$. Put a one at every candidate in that class.
There are $(1+o(1))N/d$ ones, each isolated even across the seams.
The first $J$ sites and the last site have been reserved as zeros.
Each one contributes two switches inside its shell. The chosen class
gives at least $(1-o(1))NJ/d$ **distinct** good starts since $J<d$.

Now realize this $y$ by the [bounded-gap version](GapSparseModel.lean)
of the sparse theorem. For $t=n+L$ its tail $G^*_{t}$ differs from
$G_t$ by $O(\sqrt{\log N})$ uniformly, since displacements are at most
$\sqrt{\log(t+2)}$ eventually and
$\sqrt{\log(t+j+2)}≤\sqrt{\log(t+2)}+\sqrt j$. Consequently every
good start above satisfies
$$
 \frac{G^*_{n+L}}{2^L}≤\frac1{4\sqrt B}
 <2^{-J-1}≤\{2^ny\}<1/2.
$$
The selected one gives the lower phase bound, and the first digit
is zero. The positive representative is therefore greater than
$1/2$ after division by $2^L$. Thus $Q≥(1-o(1))BJ/(2d)$, as claimed.
The model has the original mod-four reading, preserves every fixed
bounded gap eventually in both directions and agrees with the
primes modulo every fixed modulus eventually. Its own sum is
irrational since it has infinitely many isolated ones with unbounded
spacing. For $r=2$ the same order of necessary switch count follows
even without a sieve. Take $j=⌈\log_2(2B\log N)⌉=O(\log B)$ in
the upper-bound argument. The exceptional condition $u_n≤2^{-j}$
would give $G^*_{n+L}≤1/2$, impossible for positive integer gaps.
Also $T→1$ persists by the uniform tail comparison. Thus the
logarithmic loss is genuine under these approximation properties.
This gives no such sharpness claim for the actual primes.

For a sharper prime-specific target put
$Z=\#\{N≤n<2N:u_n≤x_n<1/2\}$. The exact comparison is
$$
 \frac{BZ}{2N}≤Q≤T+B\frac{Z+W+1}N .
$$
Each counted start has $R_b/D>1/2$. At other starts with $x_n<1/2$
one has $R_b/D≤u_n$. On each run of first bits equal to one, the
errors $1-x_n$ double until the end of the run, so their sum on
that run is at most one. There are at most $W+1$ runs. Thus to
remove the loss it would suffice to show $Z=O(W+1)+o(N/B)$ for
the primes. This concerns overlaps of small future tails with
specific phases on long zero runs. It remains open.

In fact a start contributes to $Z$ exactly when
$R_b>D/2+bG_{n+L}$. In one direction $R_b/D=1+u_n-x_n$.
Conversely the strict inequality gives $u_n≤1+u_n-R_b/D<1/2$,
so $1+u_n-R_b/D$ is the phase by reduction modulo one. Thus the
[finite future enclosures](gap-prediction.md#two-matching-packets) can certify individual
hits and misses without knowing $S$. If $A<2^kG_{n+L}≤U$ and
$V=2^k(R_b-D/2)$, then $bU<V$ proves a hit and $bA≥V$ a miss.
An interval touching the threshold at its upper endpoint can
remain undecided. For $N=8,b=1,L=6$ the eight residues are
$24,42,14,26,46,24,46,22$. Only indices $9,12,14$ exceed 32.
Using $k=17$, their upper endpoints $642358,532590,745386$ lie
below $1310720,1835008,1835008$ respectively. Hence $Z=3$ exactly.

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
