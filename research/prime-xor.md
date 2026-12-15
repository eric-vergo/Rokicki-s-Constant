# One numerical limit for binary normality

Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra).

The [Lean statement](PrimeXorTargets.lean) defines the statistic.
The [Lean proof](PrimeXor.lean) shows the equivalence with binary
normality. Showing the limit is zero for the actual primes remains
open. For isolated Lean 4.36 reproduction use
`bash research/check-prime-xor.sh` for the statement and
`bash research/check-prime-xor-proof.sh` for the proof.

## A finite score

Let $N≥1$, $L=⌊\log_2 N⌋+1$, $p_0=3,p_1=5,\ldots$, and
$x_j=\mathbf1_{p_j≡3\pmod4}$. For $0≤m<n<N$ put
$$
 b_{mn}=\left\lceil\frac{p_n-p_m}{L}\right\rceil,
 \qquad W_{mn}=2^{-b_{mn}} .
$$
For each shift $0≤i<L$ form the binary word
$$
 v_i^{(r)}=(x_{m+i+a}\mathbin{\oplus} x_{n+i+a})_{0≤a<r},\qquad
 C_r(m,n)=L^{-2}\#\{0≤i,j<L:v_i^{(r)}=v_j^{(r)}\}.
$$
Here $\oplus$ is addition modulo two. Sample shifts with replacement.
Only the anchors are restricted to the first $N$ odd primes. The score
uses at most $N+2L-2$ odd primes and is rational.
$$
 S_N=\frac1N\sum_{m<n<N} W_{mn}
          \sum_{r=1}^L 2^{-r}\big(C_r(m,n)-2^{-r}\big).
$$
Each difference is nonnegative by Cauchy–Schwarz on the $2^r$ word
frequencies. The **single-limit criterion** is
$$
  ρ\text{ is binary normal}\quad\Longleftrightarrow\quad S_N→0.
$$

## From a small score to normality

For a nonempty set $J⊆\{0,\ldots,r-1\}$ let
$z_m=\prod_{a∈J}(-1)^{x_{m+a}}$ and
$U_J(m,n)=L^{-1}\sum_{i<L}z_{m+i}z_{n+i}$.
Expanding an equality of two words coordinate by coordinate gives
$$
 C_r(m,n)-2^{-r}
 =2^{-r}\sum_{\emptyset≠J⊆\{0,\ldots,r-1\}} U_J(m,n)^2 .
$$
Indeed each coordinate equality contributes half of one plus the
product of its two signs. The empty set gives exactly the subtracted
term. For each fixed $J$ and $r>\max J$, eventually
$N^{-1}\sum_{m<n<N} W_{mn}U_J(m,n)^2≤4^r S_N$.

Put $a_m=z_m z_{m+1}$. Its first $N$ terms have mean differing from
$N^{-1}\sum_{m<N-1} U_J(m,m+1)$ by at most $L/N$.
The omitted start costs $1/N$ and the shift by $i$ costs at most
$2i/N$ before averaging. At most $p_N/(BL)$ of these adjacent gaps
exceed $BL$ by telescoping. On all others $W≥2^{-B}$.
Cauchy–Schwarz gives, for every positive integer $B$ and $L≥r$,
$$
 \left|\frac1N\sum_{m<N}a_m\right|
 ≤\frac LN+\frac{p_N}{BLN}+2^r\sqrt{2^B S_N}.
$$
The [prime guard](SmoothedMomentTransfer.lean#L69-L81) gives
$p_N≤32NL$ eventually. If $S_N→0$, the upper limit is at most
$32/B$ for every $B$. Every nonempty product of gap signs thus has
mean zero in the limit. [Sign-product inversion](DampedRaceWalsh.lean)
and [normality of the gap digits](GapWordNormality.lean#L406-L411)
prove normality of $ρ$.

The formal [lag-one bound](PrimeXor.lean) instead removes a
triangular overlap on the mean square. Once $p_N≤32NL$, for every
$1≤r≤L$, $B≥1$ and nonempty $J⊆[0,r)$ it gives
$$
 N^{-1}\sum_{m<N} U_J(m,m+1)^2 ≤ 4^r2^B S_N + 32/B + 1/N .
$$
The average here includes $m=N-1$ using digits beyond the anchors.
The mean of these $U_J$ differs from the mean of $a_m$ by at most
$2L/N$. Cauchy–Schwarz and then $B→∞$ give the same conclusion.

## Unconditional truncation bounds

For clarity, write $d=n-m$ for index lag and let $B≥1$ be an integer.
The [triple estimate](AveragedRaceTail.lean) uses constants $C,A>0$
for the uniform prime-triple sieve and its averaged divisor bound.
The injection before applying overlap weights also gives
$$
 \#\{m<n<N:p_n-p_m≤BL,\ d>T\}≤ C_0 B^2 N/T
 \qquad(T≥1).
$$
Here $C_0=32CA(2/\log 2)^3$ works for all sufficiently large $N$
independently of $B,T$. In detail, each such pair supplies at least
$T$ distinct triples by choosing an interior prime. With $X=p_N$,
the bound for all the triples is $CAX(BL)^2/(\log X)^3$.
Use $X≤32NL$, $\log X≥\log N$ and $L≤2\log N/\log 2$ for $N≥2$.
The [Lean rank estimate](PrimeXorRank.lean) counts all the interior
choices directly inside each physical band. It sums their weighted
counts to bound $N^{-1}\sum_{m<n<N}(d-1)W_{mn}$ by a fixed constant.

Summing over physical bands $B=b_{mn}$ and using
$\sum_{B≥1}B^2 2^{-B}=6$ gives
$$
 \frac1N\sum_{d>T}W_{mn}≤\frac{6C_0}T,\qquad
 \frac1N\sum_{m<n<N}W_{mn}≤C_1:=1+6C_0,
$$
where the first sum is over $m<n<N$ of the indicated lag.
The second inequality keeps lag one separately.
Hence dropping lengths $r>R$ costs at most $C_1 2^{-R}$ and
dropping lags $d>T$ costs at most $6C_0/T$. Dropping all
$b_{mn}>P$ costs at most
$\sum_{B>P}2^{-B}(1+C_0B^2)$.
These bounds do not use normality or the prime residues.

There is also an unconditional floor from sampling with replacement.
Take $r=⌈\log_2(2L)⌉≤L$. Since $C_r≥1/L$ from the equal shifts
alone, $2^{-r}(C_r-2^{-r})≥1/(8L^2)$. By the
[prime number theorem at index N](GapPrimeScale.lean#L15-L18),
$p_N/(NL)→\log 2<1$. Eventually at least $N/2-1$ adjacent
gaps among the anchors are $≤2L$, each with weight at least $1/4$.
It follows that $\liminf L^2 S_N≥1/64$ for **any** marks at the
prime positions. In particular an $o(1/L^2)$ target would be false.

## From normality to small scores

Fix $d≥1$ and $J≠\emptyset$. Write $u_m=z_m z_{m+d}$,
the sign product with offsets $I=J\mathbin{\triangle}(J+d)$.
The largest element of $J+d$ shows $I≠\emptyset$.
For any different shifts $i,j$, the corresponding two translates
of $I$ again have nonempty symmetric difference. Under normality
the mean of $u_{m+i}u_{m+j}$ tends to zero, even if the copies
overlap. Thus for each fixed $K≥1$
$$
 Q_{K,N}=\frac1N\sum_{m<N}\left(\frac1K\sum_{i<K}u_{m+i}\right)^2
 \longrightarrow 1/K .
$$
This [fixed-shift theorem](AveragedRace.lean#L33-L60) allows stride one.

To handle the growing number $L$ of shifts, split them into groups
of size $K$ with fewer than $K$ leftovers. Convexity bounds each
squared average by the weighted average of the group squares. The
incomplete group contributes at most $K/L$. A full group starting
at $s$ has average square over $m<N$ differing from $Q_{K,N}$ by
at most $2s/N$. Extend the sum over starts to all $N$ after dropping
$W≤1$. For $N>d$ and $L≥K$ this gives
$$
 \frac1N\sum_{m<N-d} W_{m,m+d} U_J(m,m+d)^2
 ≤ Q_{K,N}+2L/N+K/L .
$$
Its upper limit is at most $1/K$ for every $K$. Every fixed
$(d,J)$ therefore contributes zero in the limit. For fixed $R,T$
only finitely many terms with $r≤R,d≤T$ remain in the sign
expansion. The bound $C_1 2^{-R}+6C_0/T$ on all other terms
can be made arbitrarily small, proving the criterion.

The [Lean moving-average estimate](PrimeXorMoving.lean) uses
overlapping groups of size $K$. Commuting the two averages costs
at most $2L/N$ at the endpoints. Replacing a mean by its
$K$-shift smoothing changes it by at most $2K/L$ and its square by
at most $4K/L$. The [formal truncation](PrimeXorForward.lean) thus
needs no convergence rate for fixed sign products, and no
independence of gap sizes and residues.

## What to check numerically

For a pair of shifts let $ℓ_{ij}≤L$ be the common prefix length of
their two XOR words of length $L$. The inner sum in $S_N$ equals
$$
 1-\frac1{L^2}\sum_{i,j<L} 2^{-ℓ_{ij}}-\frac{1-4^{-L}}3 .
$$
This follows by summing $2^{-r}$ through $ℓ_{ij}$. In particular
$ℓ_{ii}=L$. For independent fair bits on the **same prime positions**,
two distinct shifts give matching $r$-letter words with probability
$2^{-r}$. For each successive letter the constraint introduces a fresh
highest-index bit $x_{n+\max(i,j)+a}$ with coefficient one modulo two.
This proves independence of the equations even for overlaps.
Consequently the expected inner score is
$$
 \frac{1-2^{-L}-(1-4^{-L})/3}{L}.
$$
This is exactly $1/L$ of the score for the alternating stream,
whose XOR word is constant in the shift. Omitting diagonal pairs
would change both the finite prediction and the sum of squares.

Run `python3 -I -B research/check-prime-xor.py`.
It compares common prefixes, explicit word counts and sign products
for all 682 XOR patterns of length $2L-1$ through $L=5$.
Five exhaustive bit experiments check the fair expectation.
Independent trial division and full pair sums give
$S_2=5/64$, $S_4=1573/18432$ and $S_{16}=205622539/1677721600$.

For the larger checks the table gives lower and upper bounds.
All columns keep the actual prime positions. Only the marks vary.
The random column uses Python's `Random(6203).getrandbits(1)`
once per bit starting at index zero. Each weighted sum through band
24 uses integers. For any start there are at most $⌈L/2⌉$ odd
candidates in each subsequent band, so omitted terms contribute at
most $⌈L/2⌉2^{-24}$ to the normalized score. Bounds are rounded outwards.

| N | Prime bits | Alternating | Repeated 1000 | Random | Fair expectation |
|---:|---|---|---|---|---|
| 64 | [0.14528457, 0.14528482] | [0.80789519, 0.80789544] | [0.18549259, 0.18549284] | [0.11015394, 0.11015419] | [0.11541359, 0.11541384] |
| 256 | [0.11983442, 0.11983473] | [0.84192370, 0.84192401] | [0.19618359, 0.19618390] | [0.09893621, 0.09893652] | [0.09354707, 0.09354738] |
| 1024 | [0.09257582, 0.09257619] | [0.83639232, 0.83639269] | [0.19255735, 0.19255771] | [0.08358488, 0.08358525] | [0.07603566, 0.07603603] |
| 4096 | [0.07361873, 0.07361916] | [0.84473069, 0.84473111] | [0.19242355, 0.19242397] | [0.06648642, 0.06648685] | [0.06497928, 0.06497971] |
| 16384 | [0.06219837, 0.06219886] | [0.85258686, 0.85258735] | [0.19522282, 0.19522331] | [0.05555718, 0.05555766] | [0.05683912, 0.05683961] |

The periodic controls have identical physical counts to the prime
sample. Even the first length gives a positive lower bound for the
alternating control when a positive fraction of adjacent gaps are
$O(L)$, as guaranteed by telescoping. The finite decrease in the
actual prime column does not determine its limit.

An arithmetic estimate to try next is a power saving in $L$ for
$S_N$ itself. The independent fair prediction has size $O(1/L)$
by the unmarked mass bound. The equivalence requires only $o(1)$.
A power saving would be stronger, and disagreement with that rate
would not refute normality. Two companion results on paper classify
[which sign orders suffice](prime-xor-orders.md) and
[which physical weights suffice](prime-xor-weights.md) to detect
normality of all binary streams at the odd-prime positions.
The first separates all two-sign terms from the other correlations.
The second gives a sharp obstruction for reciprocal distance weights.
