# Normality from fixed-order averages over selected primes

Authors: Eric Vergo, OpenAI Codex.

**The open input is a signed cancellation estimate.** The reduction
does not prescribe the unmarked prime counts or a Poisson law. Lean
also takes an explicit bound on absolute moments. The argument below
derives that bound on paper from Gallagher's unconditional estimates.

## The signed input

Enumerate odd primes from $p_0=3$ and mark residues one and three
modulo four by bits zero and one. Fix a word $w$ of length $L=r+2$
and a positive integer $B$. At sample size $N$ use width
$H=B(⌊\log_2 N⌋+1)$. Start at every $m<N$. For each $d≥0$ take
endpoint $n=m+r+1+d$ when $p_n≤p_m+H$. Choose $r$ of the $r+d$
interior primes in increasing order. The two endpoints and the chosen
interior primes spell a word $v$. Define
$$
 a_d=\frac1N\sum_{m,\,\text{choices at }d}
     (\mathbf1_{v=w}-2^{-L}),\qquad
 M_k=\sum_{d=0}^H\binom dk a_d .
$$
Only the starting primes have a sample cutoff. The right endpoint of
the window is included. The binomial factor chooses $k$ more primes
from those skipped. Thus $M_k$ is a signed average over selections of
**exactly $L+k$ primes**, with no exclusion between selected positions.
The first and last are marked, and among the $r+k$ interior positions
all choices of $r$ marks are summed. The others carry no residue test.

For every fixed $k≥0$ the signed premise is $M_k→0$ as $N→∞$.
The second Lean premise is that there are $C,A>0$ such that for each
fixed $k$ eventually
$$
 \sum_{d=0}^H\binom dk |a_d|≤C A^k.
$$
Here absolute values are taken after grouping by $d$. The onset may
depend on $k$. Neither premise asks for a growing range of orders with
a single cutoff. [Exact Lean definitions](PrimeMomentTargets.lean#L16-L48).

At length two and order zero the first premise already asks for a
specified residue pair to have one quarter of all pairs with first
prime in the sample and height gap at most $H$, up to $o(N)$ error.
This concerns all positive gaps through $H$, including nonconsecutive
pairs. The required cancellation has not been proved here.

## Two sufficient choices of windows

* For each word choose one $B≥32(L-1)2^L$ and impose both premises.
  [Individual-word implication](PrimeMomentNormality.lean#L77-L95).
* For each $M$ choose $r≥M$ and $B≥M(r+1)$, then impose both premises
  for **every** mark $w$ of length $r+2$ with that same $B$.
  This permits sparse lengths and, for example, $B=⌈L\log L⌉$ there.
  [Sparse target](PrimeMomentSparseTargets.lean#L14-L20) ·
  [Proof for ρ](PrimeMomentNormality.lean#L97-L110).

Both imply binary normality of ρ. In the second version the chosen
length and width multiple are fixed before taking the limit in $N$.
No further limit in the width is needed for a given shorter word.

## Why the inversion works

At finite $H$, $a_0=\sum_k(-1)^k M_k$ by the binomial theorem.
Taking limits in this growing alternating sum directly would require
unavailable uniform control. Instead write
$$
 F_k(x)=\sum_{d≥k}\binom dk a_d x^{d-k}.
$$
For $0≤h≤x≤1$, the error on replacing $F_k(x-h)$ by
$\sum_{i<R}(-h)^i\binom{k+i}k F_{k+i}(x)$ is at most
$h^R\binom{k+R}k\sum_d\binom d{k+R}|a_d|$.
This follows by Pascal recursion on the remainder for each monomial.
For fixed $k,R$ the error is eventually bounded by
$C(2A)^k(2Ah)^R$. Choose $h=1/J$ with an integer $J>2A$.
For each step choose a finite $R$ after fixing the tolerance, then
take $N$ sufficiently large. All fixed-order limits at the new center
are zero. In $J$ steps this gives $F_0(0)=a_0→0$.
[Finite inversion](MarkedMomentFinite.lean) ·
[Geometric continuation](MarkedMomentGeometric.lean).

The term $a_0$ uses consecutive words whose endpoints fit the window.
Their counts divided by $N$ are eventually at most $2/2^L$. The sum
of spans over starts is at most $(L-1)p_{N+L-1}$ by telescoping.
The [guard-prime bound](PrimeStripHeight.lean#L13-L43) gives a missed
fraction at most $32(L-1)/B$ eventually. In the sparse case first
sum covered counts over extensions of a fixed length-$l$ word to
length $L$. The covered bound becomes $2/2^l$, and only then restore
the missed starts. Choose $M≥\max(l,32·2^l)$, obtaining $3/2^l$.
[Counting bridge](PrimeMomentBridge.lean) ·
[Domination implies normality](GapWordNormality.lean#L378-L403).

## Why the absolute estimate is available

This is a mathematical deduction from
[Gallagher, *On the distribution of primes in short intervals*, p. 5, (3)–(4)](https://doi.org/10.1112/S0025579300016442).
Take $X=p_{N-1}$ and write $H∼λ\log X$ with $λ=B/\log 2$, by the prime
number theorem. At any fixed order $u≥1$, sum over integer windows
$(x,x+2H]$, $1≤x≤X$. Their mean number of increasing $u$-prime selections
has upper limit at most $(4λ)^u$. Indeed, (4) gives the uniform factor
$2^u u!$ times the singular series for admissible distinct offsets.
The sum in (3) averages that series over ordered offsets. Restricting
to increasing offsets cancels the factorial. An inadmissible tuple
has at most $u$ exceptional starts, negligible at fixed $u$.

An anchored selection of $ℓ$ successors within $H$ of a starting prime
$p>H$ belongs to each window with $x=p-H,\dots,p-1$. Each selection
in a window identifies its own minimum. The excluded small starts cost
$O_ℓ(H^{ℓ+1})$ selections. Divide by $HN$ in the window sum and use
$N∼X/\log X$ to get an upper limit $(4λ)^{ℓ+1}/λ$ per start.
Putting $ℓ=r+k+1$ and choosing the $r$ marked interiors gives the bound
$\binom{r+k}r(4λ)^{r+k+2}/λ$. This dominates even the average with
absolute values taken before summing selections. One may use
$A=8λ$, $C=2^{r+1}(4λ)^{r+2}/λ$, allowing a factor two for eventuality.

Gallagher's Theorem 1 uses a uniform prime-tuple assumption for a
Poisson law. The argument here uses only his unconditional upper
estimates. [Lemke Oliver and Soundararajan, pp. 7–8, (2.5)–(2.9)](https://arxiv.org/pdf/1603.03720#page=7)
use inclusion–exclusion for consecutive residues and discuss finite
truncations and uniformity. The signed premise here is a distinct
sufficient condition. This comparison establishes no novelty claim.

## Strict cutoff fixture

```sh
python3 -I scripts/prime_word_moments.py --cutoff 13 --width 10 --word 101
python3 -B -m unittest discover -s tests -p test_prime_word_moments.py -v
```

Starts are 3, 5, 7, 11. Prime 13 cannot start but can end the window
at 3. By $d=0,1,2$ there are $(4,8,3)$ total and $(1,3,0)$ marked
selections. Multiplying by $2^L N=32$ gives signed coefficients
$(4,16,-3)$ and moments $(17,10,-3)$. Alternating inversion recovers
$17-10-3=4$. The CLI accepts any finite width, separately from the
logarithmic schedule in the theorem. Independent enumeration checked
the fixture. It gives no limit estimate.

## The short prime race

Here **both** endpoints must belong to the first $N$ odd primes. Write
$σ_m=1$ for residue one modulo four and $σ_m=-1$ for residue three.
Use every integer translate $(x-H,x]$ and extend the prime support by
zero outside the sample. For positive $H,N$, set
$$
 E(H)=\sum_{x∈ℤ}\left(\sum_{m<N:\ x-H<p_m≤x}σ_m\right)^2,
 \quad
 T_k(H)=\sum_{0≤m<n<N}σ_mσ_n\binom{n-m-1}{k}(H-p_n+p_m)_+.
$$
This is an uncentered second moment of the difference of the two
prime counts. No subtraction of the empirical race mean is made.
The sign product is $+1$ exactly when the gap is divisible by four.
At fixed support the following are exact:
$$
 E(H)=HN+2T_0(H),\qquad
 E(H+1)-E(H)=N+2\sum_{m<n<N:\ p_n-p_m≤H} σ_mσ_n.
$$
A prime contributes to $H$ translates. The number of common translates
is the overlap length in $T_0$. A pair at gap exactly $H$ contributes
zero to $T_0(H)$ and one sign product to the sum in the difference.
[Definitions](PrimeRaceTargets.lean) · [Finite identities](PrimeRaceEnergy.lean#L59-L85).
An [unconditional lower bound](prime-race-lower-bound.md) gives
$\liminf E(H)/(HN)≥1/2$ for widths through every fixed power of
the logarithm of the prime cutoff.
An asymptotic for $E(H)$ cannot simply be differenced without an
appropriate error estimate.

### A sufficient signed input for all four pairs

For arbitrarily large fixed integers $B$, with $H=B(⌊\log_2 N⌋+1)$,
the missing signed input is
$$
 \frac{T_k(H)}{HN}→0\quad\text{for every fixed }k≥0.
$$
Choose $B$ before the orders and take $N→∞$ with each order fixed.
Order zero is exactly $E(H)/(HN)→1$. The higher orders weight a pair
by the number of choices of $k$ intervening primes. In Lean their
definition is by grouping first according to $d=n-m-1$.
[Signed pair identity](SmoothedRace.lean#L53-L73) ·
[Explicit transfer hypotheses](SmoothedMomentTargets.lean#L15-L54).

For a general statistic $F$ of a selected length-$r+2$ word with
$|F|≤1$, replace the sign product by $F$ and let $d=n-m-1-r$ count
unselected interior primes. Sum over the choices of the $r$ selected
interiors. Divide by $HN$. Lean again includes a geometric bound on
absolute binomial moments of the grouped coefficients. The same
Gallagher majorant applies on paper since overlap divided by $H$ is
at most one and imposing the endpoint cutoff only decreases the
absolute majorant. The signed conditions with and without smoothing
are separate hypotheses.

Inversion first gives a vanishing weighted average on consecutive
words at each admissible $B$. The discrepancy from the full consecutive
average is eventually at most
$$
 \frac{32(r+1)}{B}+\frac{r+1}{N}.
$$
The first term bounds the loss of weight by the sum of spans. The
second accounts for the final starts whose words leave the support.
Choosing $B$ by tolerance and then $N$ removes both losses. In
particular [all centered indicators](SmoothedMomentTransfer.lean#L81-L157)
would give binary normality of ρ.

For pairs the recovered statistic is $N^{-1}\sum_{m<N}σ_mσ_{m+1}$,
including the first successor beyond the sample. Its convergence to
zero is **equivalent** to the four frequencies tending to $1/4$.
The two one-coordinate means tend to zero by the [one-digit
theorem](../RokickiConstantPNT/DigitDensity.lean#L75) and a single
shift. Expand the four indicators as
$(1+aσ_m)(1+bσ_{m+1})/4$ for $a,b∈\{1,-1\}$.
The all-orders input above is sufficient. No converse to that input is
claimed. [Pair equivalence and implication](SmoothedRace.lean#L144-L170).

### Why a fixed truncation can fail at every width

The following is a deterministic model, independent of the prime
theorems. For any fixed $K≥0$ it has the correct first-order counting
scale, balanced residues and vanishing normalized $T_k$ for every
$0≤k≤K$ at every fixed $H/\log N→λ>0$. Its adjacent sign product
has a positive limiting mean. Thus those conditions alone cannot
justify truncating the inversion. The model makes no claim to match
the arithmetic distribution of primes.

Use blocks of $D=K+3$ points. In a reference interval $[0,D)$ place
a point at zero and one at $τ=D/2$. Use $K+1$ fair bits to choose
$d$, their sum. Put $d$ points evenly spaced strictly between zero
and $τ$ and $K+1-d$ evenly spaced strictly between $τ$ and $D$.
Give all points except $τ$ independent fair signs. The sign at $τ$
is the first sign multiplied by $(-1)^d$. This uses $2K+3$ input
bits. To fix a deterministic sequence, read disjoint blocks of
$2K+3$ bits of any binary normal stream. Normality in a power of the
base gives product frequencies for every fixed number of neighboring
labels. Consequently all averages below can be computed by uniform
finite enumeration of labels.

For block $b$ sufficiently large and offset $u$ put its point at
$Db\log(Db)+u\log(Db)$ rounded to the nearest integer in residue
one or three according to its sign. Minimum spacing inside a layout
and to the next block grows proportionally to $\log b$. Thus rounding
preserves order eventually and the resulting points satisfy
$q_n=n\log n+O_K(\log n)$. A finite initial portion is irrelevant.

For starts $m≥N/\log N$, the scaled distance to a point at offset $v$
in a block $e$ blocks later converges uniformly to $De+v-u$ for each
fixed $e$. The triangular factor divided by $H$ is continuous even at
the width boundary. For $m≥\sqrt N$ at most a bounded number of
neighbors occur, with bound depending on $K,λ$. The discarded portion
between $\sqrt N$ and $N/\log N$ therefore costs $o(N)$ after division
by $H$. Earlier starts cost $O(\sqrt N H^{k+1})=o(N)$ at fixed $k$.
These bounds also give a geometric envelope for the limiting absolute
moments by bounding the number of possible interiors for the late
starts. They do not give a Poisson law for unmarked window counts.

Conditional on the layouts, all distinct sign products have mean
zero except the endpoints $0,τ$ of a single block. Their common physical
separation has limiting scale $τ$ for every $d$, while their number
of interior points is $d$. Hence
$$
 \lim\frac{T_k(H)}{HN}
 =\frac{(1-τ/λ)_+}{D\,2^{K+1}}
   \sum_{d=0}^{K+1}(-1)^d\binom{K+1}d\binom dk.
$$
The sum vanishes for $k≤K$ by the binomial theorem.
[Lean checks exactly this finite cancellation](FiniteMomentObstruction.lean)
and the first surviving term. The passage to the limiting model is a
mathematical argument outside Lean. At $k=K+1$
only the last term remains, nonzero when $λ>τ$. An adjacent pair of
these two special points occurs precisely for $d=0$, giving limiting
adjacent correlation $1/(D·2^{K+1})$. For instance $K=0$ gives three
points per block and correlation $1/6$ despite the correct leading
second moment at all widths. The argument uses triangular weights.
It does not assert rectangular cancellation at resonant widths.

### Exact race checks

At cutoff 13 use only primes 3, 5, 7, 11, with signs $-,+,-,-$.
At width 10 the signed overlap terms for pairs in lexicographic order
are $-8,6,2,-8,-4,6$. The diagonal is 40 and $T_0=-6$, so $E(10)=28$.
The rectangular sum is zero and $E(11)=32$. The next two moments
are $T_1=6+2·2-4=6$ and $T_2=2$. Alternating inversion gives
$-6-6+2=-10$, exactly the weighted adjacent sum $-8-8+6$.

| Strict cutoff | Width | $N$ | $E(H)$ | $HN$ | $T_0$ | $T_1$ | $T_2$ | $T_3$ | Weighted adjacent sum |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | 10 | 4 | 28 | 40 | −6 | 6 | 2 | 0 | −10 |
| 10000000 | 16 | 664578 | 8701620 | 10633248 | −965814 | −31992 | 15520 | 338 | −918644 |
| 10000000 | 32 | 664578 | 16651552 | 21266496 | −2307472 | −23418 | 44860 | −26126 | −2223968 |

```sh
python3 -I scripts/prime_race_windows.py --cutoff 13 --width 10 --width 11 --order 3
python3 -I scripts/prime_race_windows.py --cutoff 10000000 --width 16 --width 32 --order 3
python3 -B -m unittest discover -s tests -p test_prime_race_windows.py -v
bash research/check-marked-moments.sh
```

An independent sieve, direct window counts and pair enumeration matched
the three rows. These finite samples show substantial negative signed
overlap at the tested scales. They establish no asymptotic conclusion.
