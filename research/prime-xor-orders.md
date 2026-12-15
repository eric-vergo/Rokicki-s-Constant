# Removing bounded sign orders from the prime XOR score

Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra).

These are deductions on paper from the [single-limit criterion](prime-xor.md).
All estimates use the actual odd primes as anchor positions. A sign is
$σ_j=(-1)^{x_j}$ with $x_j=\mathbf1_{p_j≡3\bmod4}$.
The algebra also works with arbitrary signs. Throughout, **order** counts
distinct formal sign indices after cancellation of repetitions.
It does not count distinct numerical values or distinct prime gaps.

## An equivalent limit at arbitrarily high fixed order cutoffs

In the [score](PrimeXorTargets.lean) write $L=⌊\log_2N⌋+1$, $d=n-m$
and $W_{mn}=2^{-⌈(p_n-p_m)/L⌉}$. Expand the collision excess into
squares as in the [finite sign identity](PrimeXorExpansion.lean).
For $J⊆[0,r)$ nonempty, define $I=J\triangle(J+d)$ and
$y_t=\prod_{a∈I}σ_{t+a}$. This contributes
$$
 \frac{W_{mn}}{N4^rL^2}\sum_{i,j<L}y_{m+i}y_{m+j}.
$$
Its summand at $(i,j)$ has order $|(I+i)\triangle(I+j)|$.
For a fixed integer $R≥0$, write $S_N^{>R}$ for the sum retaining
only summands of order strictly greater than $R$.

**Claim.** For each fixed $R$, binary normality is equivalent to
$S_N^{>R}→0$, and also to $\limsup_N S_N^{>R}≤0$.

To prove this, let $A_N$ retain the *whole square* at $(d,r,J)$ if
$2|I|>R$, and zero otherwise. Then $0≤A_N≤S_N$. If $|i-j|≥r+d$ the
supports are disjoint, and the two rules agree. The discrepancy for
one mask before multiplying by $W_{mn}/(N4^r)$ is at most $2(r+d)/L$,
since at most that proportion of ordered shift pairs are close.
At bounded $d,r$ this gives $o(1)$ after summation. Both rules
are bounded in absolute value by one per mask, before its weight.
Thus the [unconditional tails](prime-xor.md#unconditional-truncation-bounds)
give $S_N^{>R}=A_N+o(1)$ by first truncating $r,d$ and then taking
$N→∞$. In particular a nonpositive upper limit forces $A_N→0$.
Normality suffices by $A_N≤S_N$.

Now suppose $A_N→0$. For $d=1$, every finite nonempty even-cardinality
set $I$ is $J\triangle(J+1)$ for some finite nonempty $J$. In fact
pair its elements in increasing order and take the union of the
half-open integer intervals from each first element to its mate.
If $2|I|>R$, the full square for this $J$ survives. Use a fixed
$r>\max J$. The [lag-one argument](prime-xor.md#from-a-small-score-to-normality)
bounds the absolute mean of $y_t$ by
$L/N+p_N/(BLN)+2^r\sqrt{2^BA_N}$ for each integer $B≥1$.
It tends to zero by sending $N→∞$ and then $B→∞$.

Suppose some nonempty finite set $E$ of offsets gives a sign product
$f(t)=\prod_{a∈E}σ_{t+a}$ with positive upper absolute mean.
Pass to a subsequence with absolute mean at least $δ>0$.
Choose integers $D>\max E$ and $M>4/δ^2$. Each of the $M$ translates
$f(t+iD)$ has mean differing from that of $f$ by at most $2MD/N$.
By Jensen the mean square of their average is at least $δ^2/4$
eventually along the subsequence. The diagonal contributes exactly
$1/M$, so some fixed distinct $i,j$ have product mean with positive
upper limit by finite pigeonholing. Their supports are disjoint.
This doubles the support size and produces an even set. Finitely
many applications give an even set with twice its size greater than
$R$, contradicting the preceding paragraph. Every nonempty sign
product has mean tending to zero, which gives normality by
[sign inversion](DampedRaceWalsh.lean).

This argument concerns any **fixed** cutoff. It gives no rate
uniform in $R$, and no unconditional vanishing of the individual
four-sign contribution. For example, under constant signs, even the
$r=1,d=1$ terms with $|i-j|>1$ have order four and all equal one.
Their total is bounded below by a positive constant by telescoping
the adjacent gaps and using $p_N≤32NL$ eventually.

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
