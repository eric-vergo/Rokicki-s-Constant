# Removing bounded sign orders from the prime XOR score

Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra).

The [Lean classification](PrimeXorParity.lean) extends the
[single-limit criterion](prime-xor.md).
All estimates use the actual odd primes as anchor positions. A sign is
$σ_j=(-1)^{x_j}$ with $x_j=\mathbf1_{p_j≡3\bmod4}$.
The algebra also works with arbitrary signs. Throughout, **order** counts
distinct formal sign indices after cancellation of repetitions.
It does not count distinct numerical values or distinct prime gaps.

## Exactly which sign orders suffice

Let $S⊆\mathbf N$ be fixed. On the first $N$ odd primes use an
arbitrary binary stream for the marks while keeping the physical
weights. Rewrite the [score](PrimeXorTargets.lean) by its
[finite sign expansion](PrimeXorExpansion.lean), with $L=⌊\log_2N⌋+1$,
$d=n-m$, $W_{mn}=2^{-⌈(p_n-p_m)/L⌉}$. For a nonempty
$J⊆[0,r)$ put $I=J\triangle(J+d)$ and
$y_t=\prod_{a∈I}σ_{t+a}$. This contributes
$$
 \frac{W_{mn}}{N4^rL^2}\sum_{i,j<L}y_{m+i}y_{m+j}.
$$
Its summand at $(i,j)$ has order $|(I+i)\triangle(I+j)|$.
Let $S_N(S)$ retain precisely the summands whose orders belong to $S$.

**Classification.** For a fixed $S$, the equivalence between
normality and $S_N(S)→0$ holds for every binary stream if and only
if $S$ contains a positive multiple of every positive integer.
Run `bash research/check-prime-xor-orders.sh` for the
[precise statement](PrimeXorOrderTargets.lean), proof and
[examples](PrimeXorOrderExamples.lean).
Replacing convergence to zero by $\limsup_N S_N(S)≤0$ is a paper result.

For example every tail $S=\{R+1,R+2,\ldots\}$ works with $R$ fixed.
Even the factorials alone work. The powers of two fail, as tested
by the length-three parity example below. The classification concerns
a fixed set, with no uniformity over varying cutoffs.

### Replacing filtered products by whole squares

Let $A_N(S)$ retain the whole square at $(d,r,J)$ if $2|I|∈S$, and
zero otherwise. Then $0≤A_N(S)≤S_N$ for the unfiltered score $S_N$.
If $|i-j|≥r+d$ the supports are disjoint, and the two rules agree.
The discrepancy for one mask before multiplying by $W_{mn}/(N4^r)$
is at most $2(r+d)/L$, since at most that proportion of ordered shift
pairs are close. At bounded $d,r$ this gives $o(1)$ after summation.
Both rules are bounded in absolute value by one per mask before
its weight. Thus the [unconditional tails](prime-xor.md#unconditional-truncation-bounds)
give $S_N(S)=A_N(S)+o(1)$ by first truncating $r,d$ and then taking
$N→∞$. In particular a nonpositive upper limit forces $A_N(S)→0$.
Normality suffices by $A_N(S)≤S_N$, since the
[forward argument](prime-xor.md#from-normality-to-small-scores)
applies to any normal stream at the same prime positions.

### Why meeting the multiples suffices

Suppose $A_N(S)→0$. For $d=1$, every finite nonempty even-cardinality
set $I$ is $J\triangle(J+1)$ for some finite nonempty $J$. Pair its
elements in increasing order and take the union of the half-open
integer intervals from each first element to its mate.
If $2|I|∈S$, the full square for this $J$ survives. Use a fixed
$r>\max J$. The [lag-one argument](prime-xor.md#from-a-small-score-to-normality)
bounds the absolute mean of $y_t$ by
$L/N+p_N/(BLN)+2^r\sqrt{2^BA_N(S)}$ for each integer $B≥1$.
It tends to zero by sending $N→∞$ and then $B→∞$.

Suppose some nonempty finite set $E$ of offsets with $e=|E|$
gives a sign product $f(t)=\prod_{a∈E}σ_{t+a}$ with upper absolute
mean positive. Pass to a subsequence with absolute mean at least
$δ>0$. Choose an **even** $k≥2$ with $2ke∈S$ by taking a positive
multiple of $4e$ there. Fix integers $D>\max E$ and
$M>\binom{k}2(2/δ)^k$. Each of the $M$ translates $f(t+iD)$
has mean differing from that of $f$ by at most $2MD/N$.
By Jensen the mean of the $k$th power of their average is at least
$(δ/2)^k$ eventually along the subsequence. Tuples with a repeated
index contribute in absolute value at most $\binom{k}2/M$, by
the union bound. Some fixed tuple of distinct indices therefore
has product mean with positive upper limit by finite pigeonholing.
The supports are disjoint and their union has size $ke$, even
with twice that size in $S$. This contradicts the preceding paragraph.
Every nonempty sign product has mean tending to zero, which gives
normality by [sign inversion](DampedRaceWalsh.lean).
The [sparse sign implication](SparseWalsh.lean) is formalized with
an [exact count of repeated tuples](SparseWalshMoment.lean).
Run `bash research/check-sparse-walsh.sh`.

### Why missing a family of multiples fails

Lean constructs a [fair block source](PrimeXorBlockSource.lean)
using orthogonality of distinct translates, summable second moments
at square sample sizes and interpolation. The [cyclic code](PrimeXorParityTargets.lean)
takes adjacent XOR within each block. Its [limits](PrimeXorParityLimit.lean)
give the counterexample. Here is another construction.

Suppose $S$ contains no positive multiple of $t$. Choose $s≥2$ a
multiple of $t$. Use a normal sequence on the alphabet of all
$(s-1)$-tuples of signs. To be explicit, for $j=1,2,\ldots$
concatenate all length-$j$ alphabet words in lexicographic order
and repeat that cycle $2^{j^2}$ times. Every fixed word of length
$k$ occurs with its uniform frequency up to $O(k/j)$ in a cycle,
by counting starts inside the length-$j$ pieces and bounding the
boundary starts. An incomplete final cycle is negligible because its
length $j(2^{s-1})^j$ is little-oh of the previous stage length.
Weighted averaging over the complete cycles proves normality.

Append each tuple's product as its last sign, so each length-$s$
block has product one. For each fixed starting residue modulo $s$,
finite windows of blocks have the limiting law of independent uniform
product-one blocks by alphabet normality. Any proper nonempty subset
of the signs of one block has mean product zero by counting completions.
Consequently any sign product with support size indivisible by $s$
has limiting mean zero at every starting residue. In contrast,
$s$ consecutive signs have limiting mean product $1/s$, since their
product is one at block starts and has mean zero at the other phases.
This stream is not normal.

For any retained $I$ in the whole-square test, $I$ is nonempty by
the largest element of $J+d$, and $2|I|∈S$ forces $s\nmid |I|$.
Thus $y_m$ has zero limiting mean at every phase. When
$|i-j|≥s+\max I+1$, $y_{m+i}$ and $y_{m+j}$ involve disjoint
blocks. Their product has limiting mean zero by the same finite
block law. For every fixed $K$ the mean square of the $K$-shift
average has upper limit at most $2(s+\max I+1)/K$ by counting the
remaining pairs. The [moving average argument](PrimeXorMoving.lean)
bounds the mean square at length $L$ by that at $K$ plus
$2L/N+4K/L$. Send $N→∞$ then $K→∞$. Since $W≤1$ and the square is
nonnegative, the physically weighted term also vanishes. Finite
truncation gives $A_N(S)→0$, completing the counterexample.

This classification gives no unconditional vanishing of the
individual four-sign contribution. For example, under constant
signs even the $r=1,d=1$ terms with $|i-j|>1$ have order four and
all equal one. Their total is bounded below by a positive constant
by telescoping adjacent gaps and using $p_N≤32NL$ eventually.

## Exact two-sign terms

Only equal shifts contribute order zero, since a nonempty finite set
cannot equal a positive translate of itself. Their exact total is
the [fair expectation](prime-xor.md#what-to-check-numerically).
All orders are even. For two unequal shifts take $j=i+h$, $h>0$,
and count both orders. Put $J(X)=\sum_{a∈J}X^a$ over $\mathbf F_2$.
Order two means precisely
$$
 J(X)(1+X^d)(1+X^h)=X^a(1+X^k)
$$
for some $a≥0$, $k>0$. This gives the two signs at offsets $i+a$
and $i+a+k$ from $m$. The solution is unique for each $a,k$, and
exists exactly when
$$
 2\operatorname{lcm}(d,h)\mid k,
 \qquad a+k-d-h<r.
$$
Indeed divisibility by each factor alone forces $d\mid k,h\mid k$
by reduction modulo the corresponding binomial. The multiplicity
of $1$ as a root of $1+X^b$ is $2^{v_2(b)}$ by extracting the
largest power of two and differentiating the odd part. For the
product the multiplicities add, forcing $v_2(k)>\max(v_2(d),v_2(h))$.
Conversely both factors divide $1+X^{\operatorname{lcm}(d,h)}$,
whose square divides $1+X^k$ under this condition. The degree gives
the remaining restriction.

In particular $k≥2\max(d,h)$, so $a+|d-h|≤a+k-d-h<r$.
For a fixed $d,r,h$ there are at most $b(b+1)/2$ choices of $(a,k)$,
where $b=\max(r-|d-h|,0)$. Summing over $h$ gives at most
$\sum_{u=1}^r u^2$ choices. There are at most $2L$ ordered shift
pairs per choice. If $M_N=N^{-1}\sum_{m<n<N}W_{mn}$, the absolute
two-sign contribution is at most
$$
 \frac{2M_N}{L}\sum_{r≥1}4^{-r}\sum_{u=1}^r u^2
 =\frac{160M_N}{81L}.
$$
Thus it vanishes unconditionally since $M_N=O(1)$. In particular
a nonvanishing excess cannot come from these two-sign terms alone.
The weights depend on actual prime positions, so this is a
decomposition by explicit sign factors, without any assertion of
independence between signs and weights.

## Numerical check

Run `python3 -I -B research/check-prime-xor-pairs.py`. It compares
the divisibility rule to every mark and ordered shift pair in 96
tables for $L≤8$. The two-sign computation is exact at every $N$ shown
because $d≤h+r-1≤2L-2$ and the weights are dyadic rationals.
For the other columns the script uses the
[band 24 bounds](prime-xor.md#what-to-check-numerically) and rounds
outward. Centering subtracts the full order-zero diagonal.
The adjacent column restricts the two-sign sum to $d=1$. The
surviving sign indices themselves can be farther apart.

| $N$ | Centered score | Two signs | Two signs at adjacent anchors | Four or more signs |
|---:|---|---|---|---|
| 2 | [0.02343750, 0.02343750] | [0.03125000, 0.03125000] | [0.03125000, 0.03125000] | [−0.00781250, −0.00781250] |
| 256 | [0.02628705, 0.02628765] | [−0.00368925, −0.00368924] | [−0.00220903, −0.00220902] | [0.02997629, 0.02997690] |
| 4096 | [0.00863903, 0.00863988] | [−0.00157216, −0.00157215] | [−0.00156362, −0.00156361] | [0.01021119, 0.01021204] |
| 16384 | [0.00535877, 0.00535973] | [−0.00123655, −0.00123654] | [−0.00089606, −0.00089605] | [0.00659531, 0.00659627] |

The finite estimates do not show convergence. In particular the
centered or filtered sums need not be nonnegative at finite $N$.
