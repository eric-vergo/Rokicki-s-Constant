# How fast do the prime-distance weights need to decay?

Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra).

The [Lean proof](PrimeXorKernel.lean) covers the integrable case
for every fixed order filter. The [nonintegrable obstruction](PrimeXorDivergence.lean)
covers every filter retaining a positive multiple of four. Use the [prime XOR score](prime-xor.md)
with the same $N,L=⌊\log_2N⌋+1$, words, shifts and lengths. Keep the
prime anchors fixed, let the binary stream be arbitrary, and replace
$W_{mn}$ by $w(t_{mn})$, where $t_{mn}=(p_n-p_m)/L$.
Assume $w$ is positive, finite and nonincreasing on $[0,∞)$.
Write $S_N(w)$ for the resulting score.

**Universal classification.** The equivalence between normality and
$S_N(w)→0$ holds for every binary stream exactly when
$\int_0^∞w(t)\,dt<∞$. For $w(t)=(1+t)^{-s}$ this means $s>1$.
For the reciprocal kernel and all larger kernels the score stays
bounded away from zero for **every** stream by a deterministic
lower bound below.

## What integrability gives

[Kernel transfer](PrimeXorKernelTargets.lean) in Lean holds even
for a fixed filter that fails to detect normality. The [pair sieve](PrimeXorKernelPairs.lean)
bounds the number of pairs at distance at most $B$ by $CBN$
simultaneously for all integer $B≥0$. For $t≥2K$ one has
$w(t)≤w(⌊t/2⌋+K)$. [Summation by parts](PrimeXorKernelBuckets.lean)
bounds the normalized mass of this majorant by
$2C\sum_{i≥K}w(i)$, which tends to zero. On bounded distances
both weights have positive lower bounds. This [compares](PrimeXorKernelTransfer.lean)
nonnegative pair statistics in both directions, and the
[overlap bound](PrimeXorKernelScore.lean) handles signed terms.
Run `bash research/check-prime-xor-kernel.sh`.

Here is a second proof for the unfiltered case.
For each integer $B≥1$, at most $BN$ pairs have rank $d=n-m≤B$.
The [triple estimate](prime-xor.md#unconditional-truncation-bounds)
gives at most $C_0BN$ others with $t_{mn}≤B$ by using $T=B$.
This is uniform in $B$ once $N$ is sufficiently large. Thus the
normalized pair mass in $2^j<t_{mn}≤2^{j+1}$ is at most
$2^{j+1}(1+C_0)w(2^j)$. These bounds are summable by comparison
with the integral on $[2^{j-1},2^j]$. At $t_{mn}≤B$ the normalized
mass at rank $d>T$ is at most $w(0)C_0 B^2/T$. Truncate first
distance, then rank, then word length. The remaining fixed terms
vanish under normality by the [moving average estimate](PrimeXorMoving.lean)
since the weight is bounded by $w(0)$.

For the converse, let $J$ be any nonempty mask contained in $[0,r)$,
$z_m=\prod_{a∈J}σ_{m+a}$, $a_m=z_mz_{m+1}$, and
$u_m=L^{-1}\sum_{i<L}a_{m+i}$. Eventually $r≤L$, so
$$
 \frac1N\sum_{m<N-1}w(t_{m,m+1})u_m^2≤4^r S_N(w).
$$
The [same lag-one argument](prime-xor.md#from-a-small-score-to-normality)
bounds the absolute mean of $a$ by
$L/N+p_N/(BLN)+2^r\sqrt{S_N(w)/w(B)}$.
Use $p_N≤32NL$ eventually, send $N→∞$, then send $B→∞$.
This direction only uses positivity on each bounded interval.

For $w(t)=(1+t)^{-s}$ with $s≥1$, Hölder and $|u_m|≤1$ give
$$
 \left|N^{-1}\sum_{m<N}a_m\right|
 ≤\frac LN+(4^rS_N(w))^{1/(s+1)}
                 (1+p_N/(NL))^{s/(s+1)}.
$$
Indeed $|u_m|≤|u_m|^{2/(s+1)}$, and use exponents $s+1$ and
$(s+1)/s$ with the two factors $(w u_m^2)^{1/(s+1)}$ and
$(1+t)^{s/(s+1)}$. Only the nearest-neighbor terms enter this bound.
Adding a nearest-neighbor reciprocal term to the original exponential
score gives the square-root estimate at $s=1$ and preserves the
equivalence. Keeping only *unweighted* nearest neighbors already
gives $L/N+2^r\sqrt{S_N}$ with $S_N$ now the nearest-neighbor score,
and uses no prime counts. If multiple ranks are wanted with the same
rate, $2^{1-d}/(1+t)$ has a geometric rank tail. These two choices
use the rank explicitly. The all-pairs classification concerns
weights depending only on physical distance.

## Why a reciprocal tail is too large for every stream

Let $N≥2^{15}$ and assume only $p_m≤32NL$ for $m<N$.
For arbitrary sign rows $v_{mi}$ with $0≤i<L$ put
$U_{mn}=L^{-1}\sum_{i<L}v_{mi}v_{ni}$. For actual shifted
signs $v_{mi}=σ_{m+i}$ the length-one contribution is
$$
 \frac1{4N}\sum_{m<n<N}\frac{U_{mn}^2}{1+t_{mn}}.
$$
For any group of $K$ rows,
$\sum_{m,n}U_{mn}^2=L^{-2}\sum_{i,j}(\sum_m v_{mi}v_{mj})^2≥K^2/L$
by retaining $i=j$. At each scale $M=2^j$ with
$⌊L/2⌋≤j<L$, one has $4L≤M≤N$. Indeed $2^j≥8j+4$ for $j≥8$
by induction. Partition the anchors by $⌊p_m/(32ML)⌋$. There are
at most $⌊N/M⌋+1≤2N/M$ bins. Cauchy gives a sum of squared bin
counts at least $NM/2$. The same-bin sum of $U_{mn}^2$ over $m<n$
is therefore at least $(NM/(2L)-N)/2≥NM/(8L)$ after removing the
diagonal and the reverse orientation.

For a given pair the sum of $1/M$ over the scales where it lies
in a common bin is at most $66/(1+t_{mn})$. Indeed if $M_0$ is the
smallest such scale then the sum is at most $2/M_0$, and
$1+t_{mn}≤1+32M_0≤33M_0$. Sum the same-bin lower bound divided
by $M$ over all scales, of which there are at least $L/2$.
The length-one contribution is at least
$$
 \frac{L/2}{4·8·66·L}=\frac1{4224}.
$$
Every other length is nonnegative. The [finite Lean statement](ReciprocalXorTargets.lean)
and [proof](ReciprocalXor.lean) isolate the row estimate and even
allow unsorted anchors by truncating negative gaps to zero.
Run `bash research/check-reciprocal-xor.sh` on the prepared Lean
4.36 checkout. For $0≤s<1$ a single group of all $N$ rows already gives
$S_N((1+t)^{-s})≥(N/L-1)/(8(1+32N)^s)$.

## A normal counterexample tailored to any nonintegrable weight

In Lean the [sparse construction](PrimeXorSparseBlocks.lean) changes
a normal stream to zero on the last $4K$ positions of samples $N=jK$,
choosing one sufficiently large $K$ for each $j=8·2^k$. The changes
have density zero. For fixed $j$ the [rank bound](PrimeXorZeroBand.lean)
at $q≤d≤K$ and [overlap error](PrimeXorDivergenceMass.lean) force
the score above one eventually when $4q∈S$.

Here is another construction. Fix $w$ with divergent integral. At stage $j≥1$ repeat the concatenation
of all binary words of length $j$ in lexicographic order. Its period
is at most $P_j=j2^j$ and $P_j$ itself is a period. For each $j$,
$\sum_{k≥1} w(256kP_j)$ diverges by monotonicity.
Choose an integer $N_j$ so large that $N_j≥4N_{j-1}$ (with $N_0=0$),
$N_j≥jP_{j+1}^2$, $L_j=⌊\log_2N_j⌋+1≤N_j/8$, the prime guard holds,
and
$$
 \sum_{1≤k≤N_j/(8P_j)} w(256kP_j)≥64j.
$$
Use stage $j$ on indices $N_{j-1}≤m<N_j$. In a full cycle any fixed
length-$r$ word has frequency $2^{-r}+O(r/j)$ by counting starts
inside the length-$j$ pieces. A partial last cycle costs at most
$P_j/N_{j-1}=o(1)$, with the same estimate for previously cut cycles
by geometric growth of $P_j$. Hence this stream is normal.

At $N=N_j$ take $d=kP_j≤N/8$ and
$⌈N/2⌉≤m<⌊3N/4⌋$. Both sign windows lie inside stage $j$, so
$U_{m,m+d}^2=1$. Telescoping gives
$\sum_{m<N-d}(p_{m+d}-p_m)≤d p_N≤32dNL$. At most $N/8$ of these
starts can have $t_{m,m+d}>256d$. At least $N/16$ admissible starts
remain for all sufficiently large $N$. Length one therefore gives
$S_N(w)≥\sum_k w(256kP_j)/64≥j$ on the chosen subsequence.
This disproves the universal criterion for this $w$.

## Reversing the quantifiers

For every fixed normal stream there is also a **nonintegrable**
positive nonincreasing weight that gives a vanishing score on that
stream. Let $H_1=1$ and use
$$
 w(t)=\sum_{j≥1}\frac{\mathbf1_{t≤H_j}}{jH_j}.
$$
After choosing $H_1,\ldots,H_j$, choose $N_j$ strictly increasing
so that the sum of the first $j$ score contributions is at most $1/j$
for all $N≥N_j$. Each fixed bounded cutoff works by the forward
argument above. Now take $H_{j+1}$ an integer at least
$\max(2H_j,N_j^2)$. The resulting weight has finite values and
infinite integral $\sum_j 1/j$. For $N_j≤N<N_{j+1}$ the term $j+1$
costs at most $(1+C_0)/(j+1)$ by the uniform pair bound. Later
terms together cost at most $2N/H_{j+2}≤2/N_{j+1}$ by the trivial
pair count. Thus the score tends to zero. No one normal stream
fails for every nonintegrable weight.

## Choosing the weight and the retained sign orders together

The [Lean theorem](PrimeXorJoint.lean) proves the
[joint criterion](PrimeXorDivergenceTargets.lean). Fix
a weight $w$ as above and a set
$S⊆\mathbf N$, possibly containing zero. In $S_N(w)$ retain exactly
the [orders in S](prime-xor-orders.md). The resulting limit detects
normality of **every** stream if and only if both conditions hold.

1. The integral of $w$ is finite.
2. The set $S$ contains a positive multiple of every positive integer.

For integrable weights the [transfer](PrimeXorKernel.lean) applies.
If $S$ retains $4q>0$, the sparse construction above handles the
nonintegrable case. Otherwise Lean compares a [fair stream](PrimeXorFair.lean)
and its cyclic parity code of length four. The [score difference](PrimeXorLocalRows.lean)
cancels order zero, leaving only ranks below $2L$. Grouping by the
right index gives rows bounded by $4w(0)L$, with zero cross-moment at
separation above $8L$. The [grid argument](PrimeXorGrid.lean) tests
$L^2$ prefixes with spacing $1+⌊2^L/L^2⌋$. Their total expected
squared sum after normalization by $2^L$ is $O_w(L^5/2^L)$.
Interpolation costs $O_w(1/L)$. The scores therefore differ by
$o(1)$ almost surely although only the first stream is normal.
Run `bash research/check-prime-xor-joint.sh`.

### Alternative proof on paper

For the other direction put $G(x)=w(0)+\int_0^xw(t)\,dt$ and
assume $G(x)→∞$. The normalized physical mass is $O(G(N))$.
Indeed all $t_{mn}≤32N$ eventually, so the dyadic argument above
stops at $32N$ and $G(32N)≤32G(N)$ by monotonicity.
For any fixed pair $(m,n)$ and length $r$, the mask
$I=J\triangle(J+d)$ has at most $2r$ elements. Only shift
differences lying in $I-I$ can give overlapping translates. There
are at most $4r^2$ such signed differences, with at most $L$ ordered
shift pairs for each. Thus the discrepancy between filtering
individual products and filtering whole squares is at most
$4r^2/L$ per mask before weighting. Summing
$4^{-r}(2^r-1)4r^2$ gives an absolute constant. Consequently the
error after all weights and normalizations is $O(G(N)/L)$,
uniformly over $S$ and the stream.

Suppose first $4q∈S$ for some integer $q≥1$. Use the periodic stages
above and take $J=[0,q)$, $r=q$. For $d=kP_j$ at a sufficiently late
stage, $d≥q$ and $2|I|=4q$. For starts in the same final interval
as above, the entire $L+q-1$ windows remain inside the stage for
large $j$. Periodicity gives $y_{m+i}=1$ at all shifts.
Thus this one family of retained squares contributes at least
$$
 \frac{4^{-q}}{16}\sum_{1≤k≤N_j/(8P_j)}w(256kP_j)
 ≥\frac{4^{-q}}{4096P_j}\big(G(N_j)-G(256P_j)\big).
$$
The inequality integrates over successive intervals starting at
$256kP_j$, through at least $N_j$. Choose $N_j$ so large that also
$G(N_j)≥2G(256P_j)$, $G(N_j)≥jP_j$ and $L_j≥jP_j$.
The whole-square sum has only nonnegative terms. The filtering
error is little-oh of $G(N_j)/P_j$. Hence the retained score is
unbounded along this subsequence of a normal stream.

Finally suppose $S$ contains no positive multiple of four.
Write $D_N$ for the order-zero contribution if $0∈S$, and zero
otherwise. This is deterministic, independent of all signs. For
$d≥2L$ the two shifted copies of
$(J+i)\triangle(J+j)$ at offsets zero and $d$ are disjoint.
Their total size is twice an even number. All positive retained
orders therefore have $d<2L$.

Use two separate probability models. In the first all signs are
independent and fair. In the second use independent length-four
blocks, each uniform among the product-one sign words. In either
model every retained positive-order product has expectation zero.
For the second model such a product must select a nonempty proper
part of some block, since its size is indivisible by four.
Write the retained score minus $D_N$ as $N^{-1}\sum_{m<N}Z_{N,m}$
by left anchor. The $Z_{N,m}$ are mean zero, bounded by $2Lw(0)$
by summing over ranks and masks, and depend only on signs with
indices in $[m,m+4L)$. In each residue class modulo $4L+4$ these
variables are independent.

For completeness, in one class of size $a$, the fourth moment
of its sum is at most $3a^2(2Lw(0))^4$ because only quadruples
with no singleton survive. Each class has $a≤2N/(4L+4)$ for
large $N$. Convexity over the $4L+4$ class sums gives
$$
 \mathbf E\left|N^{-1}\sum_{m<N}Z_{N,m}\right|^4
 =O_w(L^6/N^2).
$$
This is summable. Markov's inequality and the first Borel–Cantelli
lemma imply almost sure convergence to zero. The first model is
almost surely normal by applying the strong law to disjoint starts
in each residue class modulo each tested word length. The second
is almost surely nonnormal because the mean product of four
consecutive signs tends to $1/4$, by the same disjoint-start
argument on each block phase. If $D_N$ does not tend to zero,
the first model gives a normal stream failing the test. If $D_N$
tends to zero, the second gives a nonnormal stream passing it.
This covers inclusion of the diagonal as well as its removal.
