# Sums of early prime blocks

Authors: Eric Vergo, OpenAI Codex.

Let $B_L(u)$ be the value of the $L$-bit word beginning at digit $u$
of $ρ$, with the first digit at zero, corresponding to the prime 3.
Leading zeros are retained. In terms of prefix integers $P_n$,
$B_L(u)=P_{u+L}-2^LP_u$.

## A sufficient test

Fix a positive integer $C$. Seek unbounded lengths $L$ for which
there are starts $u<v<z≤CL$ and $w<z$ satisfying
$$
 |B_L(w)+B_L(z)-B_L(u)-B_L(v)|≤2^{⌊L/4⌋}.
$$
The [native proof](external/BlockSum.lean) gives transcendence of $ρ$
from [this hypothesis](BlockSumTargets.lean). The occurrence question
is open. The comparison is between integer sums, so carries are allowed.
The common-start cases $w=u$ or $w=v$ are allowed. The interesting case
has four distinct starts with no repeated or complementary words.

**Proof.** Write $m=⌊L/4⌋≥1$ and $T_i=2^iρ-P_i∈[0,1]$.
Then $2^L T_i=B_L(i)+T_{i+L}$, whence
$$
 2^L|T_w+T_z-T_u-T_v|≤2^m+2≤2^{2m}.
$$
Use the signed combinations
$$
 D=2^m(2^w+2^z-2^u-2^v),\qquad
 a=2^m(P_w+P_z-P_u-P_v).
$$
Since $2^u+2^v<2^z$, we have $D≥2^m$. Also
$D≤2^{m+z+1}≤(2^m)^{7C+2}$ since $L≤7m$.
Thus $|Dρ-a|≤2^{-m}≤D^{-1/(7C+2)}$. Eventually $0<a≤D$
because $0<ρ<1$ and the integer error is less than one. Use the
[mixed test](mixed-powers.md#a-symmetric-test) with $S=\{2\}$ and
five coordinates. The four signed powers cost one each. The odd
part of $a$ costs at most $D$. This proves the claim with no
reducedness condition. [Checked bound](BlockSum.lean)

More generally the same argument works on paper with $2^{(1-δ)L}$
on the right for any fixed $0<δ≤1$. Taking $m=⌊δL/3⌋$ gives
$2^{m-L}(2^{(1-δ)L}+2)≤2^{-m}$ for sufficiently large $L$.
The constants in Lean are those of the displayed quarter-length test.

## Which spacings are possible?

The [signed-block theorem](SignedBlockTargets.lean#L12-L25) uses
the [prime-grid estimate](external/ProportionalGrid.lean) directly.
Fix a nonnegative integer $C$. For all sufficiently large $m$ take any
integer coefficients $c_i$ and starts $u_i$ on a finite set, where
$$
 \sum_i c_i2^{u_i}=q2^s>0,\qquad s≤Cm,\quad q\text{ odd}.
$$
Put $n=s+m$ and let $p_n$ be the odd prime of index $n$ starting
with $p_0=3$. There exists $K=K(C)>0$ such that if some positive
$P$ satisfies $q∣2^P-1$ and $K(\log p_n)^8P<p_n^{1/6}$, then for
every length $L$ and integer $h$,
$$
 \left|\sum_i c_i B_L(u_i)-h2^L\right|
  +\frac{\sum_i|c_i|+|\sum_i c_i|}{2}>2^{L-2m}.
$$
There is no bound on the largest start or number of terms. The cutoff
in $m$ precedes all these choices. For example taking $m=⌊L/10⌋$ gives
a lower bound of $2^{4L/5}$ on the displayed left side under the
same order and valuation hypotheses.

Indeed $⌊n/(C+2)⌋<m$. Apply the prime-grid estimate at $n$ with
numerator $2^m a$ to obtain $|q2^sρ-a|>2^{-2m}$ for every integer $a$.
Use $a=h+\sum_i c_i P_{u_i}$ and bound each remainder $T_{u_i+L}$
after subtracting $1/2$. [Proof](SignedBlock.lean)

For the four starts let
$$
 Δ=2^w+2^z-2^u-2^v=2^s q>0,\qquad m=⌊L/4⌋.
$$
Any quarter-tolerance hit, even modulo $2^L$, gives a left side at
most $2^m+2≤2^{2m}≤2^{L-2m}$ for $L≥4$. Thus assuming only $s≤CL$
and using $s≤7Cm$, every positive $P$ with $q∣2^P-1$ satisfies
$$
 P\gg_C \frac{p_n^{1/6}}{(\log p_n)^8}
 \asymp_C \frac{L^{1/6}}{(\log L)^{47/6}}.
$$
The [Lean conclusion](external/SignedBlock.lean) is the first bound.
For a small check of the modular convention, take $L=8$ and
$(u,v,w,z)=(4,5,2,6)$. These four prime words have values
$52,105,205,211$. The ordinary test fails since
$205+211-52-105=259>4$. The modular test passes with $h=1$
since $|259-256|=3≤4$.
Here $Δ=20=2^2·5$ and the least positive period is four.
This illustrates the predicate, with no claim that length eight
exceeds the asymptotic cutoff.

The last comparison and subsequent deductions here are on paper.
Use $n\asymp_C L$ and the prime number theorem. The original
constraint $z≤CL$ implies $s≤CL$ since $Δ<2^{z+1}$. For four distinct
starts, $s=\min(u,w)$ by parity after removing the least power of two.
This excludes $q=1$ by taking $P=1$. Otherwise one can take
$P≤q≤2^{z+1-\min(u,w)}$ by Euler's theorem and divisibility of
$Δ$ by $2^{\min(u,w)}$. Thus for every fixed $η>0$, eventually
$z-\min(u,w)>(1/6-η)\log_2 L$.

For instance take $(w,u,v,z)=(t,t+a,t+b,t+a+b)$, $0<a<b$,
$\gcd(a,b)=1$. The odd factor is $(2^a-1)(2^b-1)$.
Since the two factors are coprime, their product divides $2^{ab}-1$.
The bound applies to $P=ab$. The coprimality cannot simply be dropped.
At $a=2,b=4$ the product is $45$, which does not divide $255$.
These necessary bounds allow all starts to have linear spacing.

## Comparison with repeated blocks

The [ordinary test](DyadicRepeatTargets.lean) asks for two equal
length-$L$ words starting at $u<v≤CL$ for unbounded $L$. This includes
a prefix with an initial word of length $U≤AP$, followed by one full
period $P$ and $L≥P/B$ matching digits, along a sequence $P→∞$
with fixed positive $A,B$. Then $v=U+P≤(A+1)BL$.
A bound of $CL$ on the number of different length-$L$ words for
unbounded $L$ also suffices by pigeonhole on the first $CL+1$ starts.
The word count is definitionally the [prime block complexity](../RokickiConstant/General/PrimeBlocks.lean#L35-L40).

For equal words, discard $M=⌊L/2⌋$ leading digits in each copy.
The tails beginning at $u+M,v+M$ differ by at most $2^{-M}$.
The resulting denominator $2^{v+M}-2^{u+M}$ lies between
$2^M$ and $(2^M)^{3C+1}$, even when the lag is bounded.
This gives the mixed criterion directly. [Pigeonhole and approximation](DyadicRepeat.lean)
· [Native application](external/DyadicRepeat.lean)
· [Adamczewski and Bugeaud, Theorems 1 and 5](https://annals.math.princeton.edu/2007/165-2/p04)

Complementary words at two early starts correspond to common words
of $ρ$ and $1-ρ$. [Adamczewski and Bugeaud, Theorem 2](https://irma.math.unistra.fr/~bugeaud/travaux/ProxNbsAlg1.pdf#page=4)
applies on paper. Equality of the two tails after fixed shifts would
make $(2^u+2^v)ρ$ an integer, impossible here.

## A separation model

Here is a proof on paper that even an exact four-word equality need
not force early repeated or complementary words. It concerns an
auxiliary binary sequence. For every $L=2^k$ fill $[4L,8L)$ by four
successive $L$-bit words. Choose the four bits in each column
independently of all other columns and shells, uniformly from
$$
 0000,\quad1111,\quad0101,\quad0110,\quad1001,\quad1010.
$$
Take the four initial bits independently fair. The sum of the first
two words equals the sum of the last two, column by column.

For distinct starts, each bit comparison has probability at most
$2/3$ of equality, and at most $2/3$ of complementarity. This follows
by counting the six patterns if the bits belong to the same column,
and by independence otherwise. For a comparison of length $r$ each
random column enters at most eight comparisons, four positions in
each of two windows. Each comparison uses at most two columns, so
greedily retaining comparisons on disjoint columns gives at least
$r/16$ independent comparisons. The probability of any equal or
complementary pair with starts at most $Cr$ is bounded by
$2(Cr+1)^2(2/3)^{r/16}$. Summation and the first Borel–Cantelli lemma
exclude infinitely many such lengths almost surely, simultaneously
for every positive integer $C$.

This sequence is even normal almost surely. For each of the four word
positions concatenate its words over successive shells. Each of these
four sequences separately consists of independent fair bits. Frequencies
of every fixed word converge to uniform by applying the strong law to
disjoint blocks in each residue class of starts. A prefix of the
original sequence is a rearrangement of prefixes of these four sequences
apart from the four initial bits. Reordering changes counts of length-$r$
words by $O(r\log N)$ at the seams of an $N$-digit prefix, negligible
for fixed $r$. This model separates the proposed tests. It supplies
no assertion about actual prime residues.

## Exact finite check

Run `python3 -I -B research/check-block-sums.py`. The [test](check-block-sums.py)
uses starts $0,…,N-1$. The first row computes the largest $L$ at which
all $N$ words are distinct, none are complementary, and two different
pairs of different words have exactly equal sums. The second uses
the full tolerance and ordering of the formal criterion.

| $N$ | 16 | 32 | 64 | 128 | 256 | 512 | 1024 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Exact and separated | 10 | 15 | 21 | 24 | 29 | 38 | 38 |
| Full test | 13 | 21 | 30 | 32 | 37 | 52 | 52 |

At $N=16,L=10$, starts $0,4,8,9$ give $717+211=309+619=928$.
At $L=38$ the witness already occurs at starts $87,223,321,387$.
The same starts at $L=52$ have absolute difference $7175≤8192$.

The computation uses 1,087 bits, including 63 guard bits. All
unordered pair sums at 64 bits are separated by at least $2^{16}+2$.
A hit at $r≥64$ would give a difference strictly below
$2^{⌊r/4⌋-(r-64)}+2≤2^{16}+2$ there by truncation. Once two words
agree or are complementary, they do so at every shorter length.
For the full test, sort pair sums labeled by the larger start in
each pair. A qualifying pair of sums has different labels. Somewhere
between them consecutive sorted sums change label at no greater
distance. The script checks this search against enumeration through
16 starts and lengths through 18.

## What scale is automatic?

Let $R(N)$ be the largest length in the full test for the first $N$
starts, with zero for no hit and infinity for unbounded hits. The
proposed criterion asks for $R(N)≥cN$ infinitely often for some $c>0$.

**Every stream.** For $N≥4$ use pairs from starts $1,…,N-1$. Partition
the possible sums into $2^{L+1-⌊L/4⌋}$ intervals of width $2^{⌊L/4⌋}$.
If $\binom{N-1}{2}$ exceeds this count then two sums lie in one
interval. If the larger starts coincide, replace that common start
in both pairs by zero. This keeps the difference unchanged and makes
the two larger starts distinct. Hence
$R(N)≥(8/3)\log_2 N-O(1)$ deterministically.

**Independent fair bits.** In this model $R(N)/\log_2 N→16/3$
almost surely. For the upper bound, the real value $x$ is uniform
on $[0,1]$. A hit at length $L$ requires
$\|(2^w+2^z-2^u-2^v)x\|≤(2^{⌊L/4⌋}+2)2^{-L}$, where the norm is
distance to the nearest integer. The nonzero integer multiplier
preserves uniform measure modulo one, even for overlapping blocks.
Summing over at most $N^4$ choices and all $L≥r$ bounds
$\Pr(R(N)≥r)$ by $O(N^4 2^{-3r/4})$. At $N=2^j$ and
$r=⌈(16/3+ε)j⌉$ this is summable for $ε>0$.

For the reverse inequality set $L=⌊(16/3-ε)j⌋$, $0<ε<16/3$,
and take the $K=⌈N/L⌉$ starts divisible by $L$. Their words
are independent and uniform on the integers in $[0,d)$, $d=2^L$.
Count hits for strictly increasing quadruples $u<v<w<z$,
one sign pattern per four-element set. Write $p=(2·2^{⌊L/4⌋}+1)/d$.
Conditioning on any three words gives probability at most $p$.
When the first three lie in $[3d/8,5d/8)$ all allowed fourth
values fit inside $[0,d)$ for large $L$, so the unconditional
probability is at least $p/64$. Two different quadruples have
joint probability at most $p^2$, by conditioning on all but one
word private to each of them. Disjoint quadruples are independent.
There are $O(K^7)$ ordered pairs of different overlapping quadruples.
Thus the variance divided by the square of the mean is
$O(1/(K^4p)+1/K)$, summable in $j$ since $K$ has order $2^j/j$
and $p$ has order $2^{-3L/4}$. Chebyshev and Borel–Cantelli give
a hit eventually. Monotonicity between dyadic cutoffs and a
countable sequence $ε↓0$ finish the proof.

These estimates are on paper. The random model describes a control,
with no independence assumption on actual prime digits. Neither
logarithmic growth nor the required linear growth follows for the
prime sequence from the table.
