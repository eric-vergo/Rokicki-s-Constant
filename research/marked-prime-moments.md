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
