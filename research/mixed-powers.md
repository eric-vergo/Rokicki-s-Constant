# A finite-prime test for transcendence of the original value

Authors: Eric Vergo, OpenAI Codex.

**Status.** The [Lean implication](MixedPower.lean) on 4.36 assumes
[one form of the Subspace Theorem](MixedPowerTargets.lean#L23-L34).
The [4.37.0-rc2 application](external/MixedSubspace.lean) proves that theorem
and specializes it to $ρ$. [Close sums of early blocks](block-sums.md)
are one resulting test. The occurrence hypotheses below are open for
$ρ$. No novelty is asserted.
The two bases in the finite test act on the **same** number $ρ=F(1/2)$.

## A symmetric test

Fix a finite set $S$ of rational primes and put
$W(x)=|x|\prod_{p∈S}|x|_p$ for a nonzero integer $x$,
where $|p|_p=1/p$. Thus $W(x)$ is the positive integer remaining after
all factors from $S$ are removed. Fix $t≥1$ and two rational linear forms
$A,B$ in $t$ variables. Suppose there is a fixed $ε>0$ and there are
integer tuples $x$ with all entries nonzero, $D=B(x)$ a positive integer
tending to infinity, $a=A(x)$ an integer, and
$$
 \left|ρ-\frac aD\right|\prod_{j=1}^t W(x_j) ≤ D^{-ε}.
$$
Then $ρ$ is transcendental. The numerator and denominator may be
unreduced signed sums, using separate summands or sharing entries.
There is no bound on the size of a summand and no restriction on
vanishing subsums. Allowing at most $t$ summands with finitely many
choices of coefficients follows by passing to a subsequence.

**Proof.** The established irrationality of $ρ$ lets us suppose for
contradiction that it is algebraic irrational. Use
[Adamczewski and Bugeaud, Theorem E, p. 555](https://adamczewski.perso.math.cnrs.fr/ComplexityI.pdf#page=9)
over $\mathbb Q$ with the real place and the primes in $S$.
Among all subsets of the original coordinates on which $a,D$ both have
fixed rational linear representations along an infinite subsequence,
choose one of least size $r$. Write $a=\sum b_j x_j$, $D=\sum c_j x_j$
in these coordinates. Dropping factors $W≥1$ preserves the inequality.
Every $(b_j,c_j)$ is nonzero. If $r=1$, $a/D$ is a fixed rational
converging to $ρ$, impossible. For $r≥2$ no proper rational subspace
can contain infinitely many selected tuples, since one coordinate could
then be eliminated from both forms.

Pass to a subsequence on which a fixed index $i$ realizes $M=\max|x_j|$.
In particular $D≤M\sum|c_j|$ and $M→∞$. At each finite place use the
coordinate forms. At infinity replace just coordinate $i$ by $ρD-a$.
Its coefficient $ρc_i-b_i$ is nonzero by irrationality, giving full
rank. The product of absolute values of the forms over all places in
this list is
$$
 \frac{|ρD-a|}{M}\prod_{j=1}^r W(x_j)
 ≤\frac{D^{1-ε}}{M}\ll M^{-\min(ε,1)} .
$$
For clarity, if $T$ is the product of the local vector norms at these
places, the projective height $H$ of Theorem E satisfies
$H≤T≤\sqrt r M$, since the other finite norms are at most one.
Dividing by $T^r$ therefore gives at most $H^{-r-η}$ eventually for
$η=\min(ε,1)/2$. Theorem E now gives finitely many proper rational
subspaces, contradicting minimality.

The [4.36 statement](MixedPowerTargets.lean#L37-L47) keeps both the
external theorem and the approximation hypothesis explicit.
It uses a finite coordinate set and prime factors outside $S$.
The external input bounds the exceptional vectors for a fixed pivot
$i$ of maximal magnitude $M$ when
$|L(x)|\prod W(x_j)≤M^{1-η}$, $0<η<1$, and $L_i≠0$.
For dimensions at least two the normalization above applies with
exponent $η/2$ after raising the height cutoff, giving finitely many
proper rational subspaces, each contained in a rational hyperplane.
In dimension one there are no large solutions since $|L_i|M>M^{1-η}$
eventually. The [height proof](MixedHeight.lean) needs only $D≤CM$
for fixed $C$. The Lean proof then eliminates one coordinate at a time
from both forms. Run `bash research/check-mixed-power.sh`.

**Source boundary.** The [cached rational theorem](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos407/ExteriorFinal.lean#L2133-L2137)
uses [rational-valued forms](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos407/PadicSubspaceDefs.lean#L179)
at infinity, 2 and 3 in dimensions 2 through 5. The pivot here has
an algebraic coefficient under the contradiction hypothesis.
[Tau Ceti’s extension theorem](https://github.com/TauCetiProject/TauCeti/blob/22551463964c5558f34eb05c0bf847b3daa36760/TauCeti/NumberTheory/DiophantineApproximation/Subspace/Theorem.lean#L112-L130)
allows a different independent family at each place with coefficients
in one common finite extension. Its source is
[Apache 2.0](https://github.com/TauCetiProject/TauCeti/blob/22551463964c5558f34eb05c0bf847b3daa36760/LICENSE)
on [Lean 4.37.0-rc2](https://github.com/TauCetiProject/TauCeti/blob/22551463964c5558f34eb05c0bf847b3daa36760/lean-toolchain).
The [upstream clean build and audit](https://github.com/TauCetiProject/TauCeti/actions/runs/49221717575/job/151424783710)
passed at this revision, with a [three-axiom allowlist](https://github.com/TauCetiProject/TauCeti/blob/22551463964c5558f34eb05c0bf847b3daa36760/scripts/Axioms.lean#L11-L32).

## Rational places in the native verification

For the [checked reduction](external/MixedConsequences.lean) take $K=ℚ$, $F=ℚ(L_j:j∈s)⊂ℝ$,
the given real embedding and any extension of each normalized
$p$-adic absolute value. Use the pivot replacement at infinity and
the coordinate forms at every finite place. The [local denominator](https://github.com/TauCetiProject/TauCeti/blob/22551463964c5558f34eb05c0bf847b3daa36760/TauCeti/NumberTheory/DiophantineApproximation/Subspace/ApproxProd.lean#L19-L38)
is the maximum norm, once per form. Thus $T=M∏_{p∈S}\max_j |x_j|_p$,
$H≤T≤M$, and the normalized product is
$$
 \frac{|L(x)|∏_jW(x_j)}{M T^r}≤M^{-η}T^{-r}≤H^{-r-η}.
$$
No primitive-vector assumption is needed. The [finite-place proof](external/MixedStrip.lean)
chooses the union $V$ of the supports of the primes in $S$ at finite
places of $ℚ$. Each support consists of the places where the local
absolute value differs from one. For every $p∈S$ the product formula
gives $p∏_{v∈V}|p|_v=1$. The other prime factors of each integer
have finite norms at most one. Thus the [height comparison](external/MixedNorm.lean)
uses only $|a|∏_{v∈V}|a|_v≤W(a)$. The [real embedding](external/MixedForms.lean)
realizes the actual coefficients, and the [extension of the finite places](external/MixedLocal.lean)
is supplied by Tau Ceti. A proper rational subspace lies in the
kernel of a nonzero rational linear form. The [last step](external/MixedHyperplane.lean)
also handles dimension one separately.

The [native application](external/MixedSubspace.lean#L16-L50) proves the
single-form theorem, [Ridout at two](RidoutAtTwo.lean#L18-L25) and
[ordinary Roth finiteness](RothFinitenessTargets.lean#L10-L18).
For any irrational real, the symmetric occurrence hypothesis alone
then implies transcendence. For $ρ$ the proof also supplies irrationality.
Thus one can instead use the binary–ternary return condition below,
the ordinary convergent two-part test or its fixed integer translate.
Each of these is sufficient. None has been shown to occur infinitely often.

The original real number and its irrationality proof compile unchanged
at the native pin. Run the following from the project root with Git,
Python 3.10 or newer, curl, shasum, zstd and tar. The first command
downloads and builds the local dependencies if absent. The second
reuses the prepared dependencies and rebuilds the local proof.
Both commands request stock kernel replay in a fresh environment.

```sh
bash research/check-mixed-native.sh --prepare
bash research/check-mixed-native.sh
```

The [launcher](check-mixed-native.sh) keeps the release, dependency
checkouts and caches under `.lake/scratch/tau437`. It checks the
Lean release digest before extracting, then checks compiler commit
`97c12b4b3a30da846df0acb6ea9bedffa21428ea`. The [preparation script](prepare-mixed-native.py)
uses Tau Ceti `22551463964c5558f34eb05c0bf847b3daa36760`,
Mathlib `a7bad5ae42e320dcf36ebf887120108d5239c727` and the other
eight pinned packages in Tau Ceti's manifest. It verifies the Git
blob hashes of the 895 imported Tau Ceti source files. It requests
only the needed Mathlib cache and compiles the Tau Ceti imports
directly from unmodified source. Existing compiled dependencies
are reused on subsequent runs. The project does not redistribute
these sources or change its default Lean version.

## A single numerator coordinate

With one coordinate $a$ for the numerator and $D=\sum x_j$ the
equivalent sufficient test up to a fixed factor is
$|ρD-a|\prod_{p∈S}|a|_p\prod W(x_j)≤D^{-ε}$ for $a≠0$.
Indeed the symmetric expression is this one times $|a|/D$.
In the reverse direction the displayed test forces $a/D→ρ$ since
$\prod |a|_p≥1/|a|$ and hence $|ρD/a-1|≤D^{-ε}$. Fixed factors
can be absorbed by decreasing $ε$. One denominator term gives the
usual [Ridout test](verified-program.md#approximations-to-the-original-value).
A related use of the Subspace Theorem to approximate a distinguished
term by almost $S$-units is [Corvaja and Zannier, Theorem 4, p. 324](https://doi.org/10.1023/A:1015594913393).
Their statement imposes separate height conditions and excludes
vanishing subsums involving the distinguished term. We use Theorem E
directly for the joint product above.

## What to look for in the prime digits

* For $S=\{2,3\}$ take $D=|2^n-3^m|$ with $n,m≥1$, and let
  $h=\lceil\log_2\max(2^n,3^m)\rceil$. Let $\|z\|$ denote distance
  to the nearest integer. Infinitely many pairs with
  $\|(2^n-3^m)ρ\|<2^{-δh}$ for some fixed $δ>0$ suffice.
  Indeed $D≤2^h$, both summands have $W=1$, and bounded $D$ cannot
  give distances tending to zero by irrationality. Choose the sign
  of the difference on a subsequence and take $a$ nearest to $Dρ$.
  Since $W(a)≤|a|≤D$ eventually, the symmetric expression is bounded
  by $\|Dρ\|<2^{-δh}≤D^{-δ}$. Measuring by $h$ gives a finite box at
  each cutoff. It only strengthens the sufficient test if the two powers
  nearly cancel. No lower bound comparing $D$ with $2^h$ is needed.
  The [Lean implication](MixedReturn.lean) uses the weaker cutoff
  $\|Dρ\|≤D^{-δ}$ at arbitrarily large $D$. It works by writing the
  two signed powers as distinct coordinates with sum $D$, charging
  the third coordinate $a$ at most $|a|$, and absorbing the factor
  $|ρ|+1$ with exponent $δ/2$. It even gives [mixed approximations](MixedReturnTargets.lean)
  for any nonzero real input satisfying the return condition.
  Irrationality is essential for the transcendence conclusion. For
  instance $x=1$ satisfies every return test with $a=D$.
  This compares the binary and ternary shifts of $ρ$ on the circle.
  It does not evaluate $F(1/3)$.
* Take $D=2^n$ and $a=⌊2^nρ⌋$, the integer spelled by the first $n$
  prime digits. If for infinitely many $n$ this integer is a signed
  sum of a bounded number of products of powers of $2,3,5$, the
  test applies with $ε=1$ since $|ρ-a/D|<1/D$. It also permits
  $\prod W(x_j)≤2^{(1-ε)n}$ for the numerator summands. Powers of
  two alone cannot work in bounded number. Adding or subtracting one
  power of two to a nonnegative binary integer, keeping it nonnegative,
  changes the number of digit transitions by at most two, by the single
  carry or borrow chain. Add all positive terms first. Boundedly many
  transitions in infinitely many prefixes would make the word eventually
  constant. This argument does not cover other prime powers.

Allowing only a bounded number $s$ of mismatches between two length-$L$
words at positions $U,U+P$ with $U=O(P)$ and $L≥δP$ already reduces to
[exact repetition](transcendence.md). Truncate to $⌈δP⌉$ positions. One
of the $s+1$ gaps gives an exact common block of length at least
$(⌈δP⌉-s)/(s+1)$ and the new starting index is still $O(P)$.
The [power-order obstruction](prime-modulus-race.md#uniform-separation-and-root-limits)
excludes small doubling orders for $D=q2^n$ at exponent above one.
The mixed difference $|2^n-3^m|$ is odd, so its dyadic depth is zero.
For the prefix test the guaranteed error is only $<1/D$.

There is no prime-specific mechanism here predicting exponential
coincidences. For uniform real $x$ in $[0,1]$ each nonzero integer
multiple is uniform modulo one. At height $h$ there are $O(h)$ candidate
pairs, so the total measure over heights $h≥H$ is at most
$\sum_{h≥H}O(h2^{-δh})→0$. This does not require independence.
Passing to positive rational $δ$ shows the target fails for almost
every real number. A finite positive hit gives no evidence by itself
for infinitely many hits.

## Spacing of binary–ternary returns

For one fixed $δ>0$ call $(i,j)$ a hit if
$\|(2^i-3^j)ρ\|_{ℝ/ℤ}≤|2^i-3^j|^{-δ}$ with nonzero multiplier.
Order any pair by binary exponent, writing the points as
$(n,m+d),(n+a,m+e)$ with $\min(d,e)=0$.
Put $H=\max(n,m)$, $k=⌊δH/8⌋$. For all sufficiently large $H$,
two hits must coincide whenever either
$$
\max(2^a3^d,3^e)^7≤k \qquad\text{or}\qquad d=e=0,\quad a^7≤k.
$$
The [precise statement](MixedJointTargets.lean) uses [closeOffsets](MixedSpacingTargets.lean).
The redundant bounds $3^d,3^e≤k$ follow in either case for $k≥1$.
Both axes are allowed. The multipliers may have opposite signs.
Infinitely many well-separated single hits remain possible.

* [Lean 4.37.0-rc2](external/MixedShiftSize.lean) gives
  $|2^i-3^j|≥2^{H/2}$ for $\max(i,j)≥H$ eventually. Indeed, the
  [two-coordinate argument](MixedShiftSize.lean) puts any exceptional
  pair of powers, sorted smaller first, on one of finitely many rational
  lines. Coprimality makes the larger entry the reduced denominator of
  that line's ratio. Equal entries require both to be one, hence
  $i=j=0$. Absolute difference one also cannot persist at large height.
* [Lean 4.33](external/MixedSpacing.lean) excludes two distinct hits at
  precision $2^{-4k}$ for every fixed $C$, eventually in $k$, uniformly
  over $0≤n≤Ck$ and arbitrary $m$. Multiply the second residual by $3^d$
  and subtract $3^e$ times the first. The remaining coefficient of $ρ$
  is $2^n(2^a3^d-3^e)$. Its parenthesis vanishes only for coincidence.
  Otherwise its absolute value is small, or in the fixed-row case
  $2^a-1$ divides a Mersenne number of small exponent $a$.
  [Multiplying by $2^k$](MixedJoint.lean) puts even bounded binary
  indices in range of the prime grid bound. The final error is at most
  $2k·2^{-3k}<2^{-k}$.
* The [transfer](MixedJointTransfer.lean) uses $C=⌈16/δ⌉$. Each hit
  satisfies the required precision, since $4k≤δH/2$. The [joint application](external/MixedJointNative.lean)
  checks both inputs together on Lean 4.37.0-rc2. Run
  `bash research/check-mixed-native.sh --joint` with the native
  cache and [pinned primitive mean sources](prime-modulus-race.md).
  The [launcher](check-joint-native.py) adapts five proofs in temporary
  copies of the Apache-2.0 BoundedGaps sources. It leaves the imported
  statements unchanged.

As a finite control take $(22,14)$ and $(23,14)$, giving multipliers
$-588665,3605639$. The first 30 prime bits give
$752048921≤2^{30}ρ≤752048922$. Subtracting the integers
$-412301,2525390$ respectively, both residuals have absolute value
below $1/16$ (multiply through by $2^{30}$ and compare with $67108864$).
This shows why the precision-$2^{-4k}$ claim is eventual even at
$a=1,d=e=0$. It gives no asymptotic counterexample.

## One period for an entire box

Fix $δ>0$, let $H=\max(n,m)$ and set $k=⌊δH/16⌋$. Take any set
$F⊆\{0,\ldots,k\}^2$ of offsets $(i,j)$ for which the distance of
$(2^{n+i}-3^{m+j})ρ$ from an integer is at most
$|2^{n+i}-3^{m+j}|^{-δ}$. Either sign and either coordinate axis are
allowed. For **all sufficiently large $H$**, the multiplier has
absolute value at least $2^{H/2}$ throughout the square, so zero is excluded.

The [native theorem](external/MixedBoxNative.lean) gives **one** positive
integer $P$ with $P^7>k$ for the whole set. At each fixed ternary offset
$j$ every binary offset $i$ has the same residue modulo $P$.
Also $P$ divides the doubled area of every triangle in $F$.
Collinear or repeated points have area zero.

* [Count](MixedArea.lean). Each of $k+1$ rows has at most
  $1+⌊k/P⌋$ entries. Since $⌊k/P⌋^7≤k^6$, the bound is
  $|F|^7≤4^7 k^{13}$ for $k≥1$. The exponent $13/7$ already follows
  from spacing within rows. The common divisor across different rows
  constrains configurations that pairwise spacing allows.
* [Control](MixedAreaTargets.lean). The offsets $(0,2r+3),(r+1,r+1),(2r+1,0)$
  have doubled area one. At $r=10$ the two determinant sums are
  $21·23=483$ and $11·23+21·11=484$. No such triple can occur in
  the eventual range when $2r+3≤k$. Taking $k=2r+3$ with $r$ growing
  makes every pair differ by at least $r$ on both axes.
  This does not give an explicit starting height.

For the proof, the [transfer](MixedBox.lean) gives precision $2^{-8k}$
with $n≤⌈32/δ⌉k$. The [prime-side result](external/MixedCluster.lean)
applies at this precision for any fixed bound $n≤Ck$, with no upper
bound on $m$. Subtract the two [coordinate minima](MixedCluster.lean)
separately from the offsets, adding them to the base indices.
The new binary base is at most $(C+1)k$. Empty or vertical sets are
immediate. Otherwise, in normalized coordinates choose an anchor $(0,d)$
and some hit with $i>0$. Eliminating the ternary term against the anchor
gives integers $A=|2^i3^d-3^j|≤2^{3k}$ and $z$ with
$|A·2^nρ-z|≤2^{-5k}$, here using $n$ for the new binary base.

All nonzero $A$ give [the same rational](MixedClusterRatio.lean)
$z/A$, since every integer cross difference has magnitude at most
$2·2^{3k}·2^{-5k}<1$ for $k≥1$. Its reduced denominator $q$
divides all $A$, and the reduced approximation has no greater error.
[Grid separation](MixedClusterDivisor.lean) after shifting by $k$
forces every positive doubling period modulo $q$ to have seventh power
above $k$. In particular $q>1$. It is odd since some $i>0$.
A hit on the ternary minimum and the congruences
$2^i3^d≡3^j\pmod q$ imply that $3$ is a unit if any ternary offset
is positive. On a horizontal line this condition is unnecessary.

Take $P$ to be the order of $2$ modulo $q$.
For three hits, raise the three congruences to the next ternary
offset in cyclic order and multiply. Reversing the cycle preserves
the right side and the factor $3^{d(j_1+j_2+j_3)}$ on the left.
[Cancellation](MixedPattern.lean) makes the two remaining exponents
of $2$ congruent modulo $P$. Their difference is the signed doubled
area. This restricts simultaneous hits while leaving isolated ones open.

## Displacements across disjoint ternary windows

Fix $δ>0$ and $C∈ℕ$. For all sufficiently large $H$, take any
$n≤CH$ and $k=⌊δH/16⌋$. An edge joins two hits as above in a box
$[n,n+k]×[m,m+k]$ with both endpoint heights at least $H$. Here
height is the larger exponent. Different edges may use arbitrary
$m$, even in disjoint ternary windows, and different binary starts
within the strip. The [native theorem](external/MixedSharedNative.lean)
gives **one** $P$ with $P^7>k$ dividing every determinant of two such
displacements. The [bound on distinct signed vectors](MixedSharedReturnTargets.lean)
is $(2k+1)(1+⌊2k/P⌋)=O(k^{13/7})$. Translating a vector to another
window does not increase this count. It gives no bound on the number
of occurrences of the same vector.

For example, take $δ=C=1$, $n=H$, $r=k-2$ and $k≥3$. In the window
at $m=0$ take offsets $(0,0),(r,r+1)$. In the window at $m=3H$
take $(1,0),(r+2,r+2)$. The displacement determinant is
$r(r+2)-(r+1)^2=-1$. At $r=10$ this is $120-121$.
The four hits cannot coexist in the eventual range, since then
$P∣1$. This checks the offsets only. It neither supplies hits nor
asserts that $k=12$ is beyond the threshold. Taking $r$ growing
keeps both displacements proportional to $H$.

At [fixed precision](external/MixedShared.lean) $2^{-8k}$ with
$n≤Ck$, eliminate each edge's ternary base to approximate $2^nρ$.
The absolute multiplier $|2^i3^{j'}-2^{i'}3^j|$ is at most $2^{4k}$
and the residual is at most $2^{-5k}$. Thus [one reduced denominator](MixedEdgeRatio.lean)
divides every multiplier, since $2·2^{4k}·2^{-5k}<1$ for $k≥2$.
A pair with binary offsets $0,a$ and $a>0$ gives the
[odd denominator](MixedSharedTargets.lean) directly, with $1<q≤2^{3k}$.
For the [unanchored result](MixedShared.lean) use any pair with
different binary offsets and absorb the denominator's power $2^t$
into $n+t≤(C+4)k$. The prime grid obstruction applies to the odd
part. When all edges are vertical, every binary displacement is zero.
If any edge changes ternary exponent, [normalizing its ternary minimum](MixedEdgeSystem.lean)
forces 3 to be a unit modulo the odd part. For horizontal edges alone
this extra condition is unnecessary. At fixed ternary displacement the
binary displacement is determined modulo $P$, giving the count.
Individual points in different windows need not have a common phase.
Isolated returns remain open.

## How far away can another pair occur?

Keep $δ>0$, $C∈ℕ$, sufficiently large $H$, $n≤CH$ and $k=⌊δH/16⌋$.
Suppose **one pair of distinct hits** in this strip, still in one
$k$-wide ternary window, has both heights at least $J≥H$.
Write $L=⌊δJ/16⌋$. The [native theorem](external/MixedFarNative.lean)
gives [one period](MixedFarPeriodTargets.lean) with $P^7>L$ for all
edges at height at least $H$. It may depend on $J$.

* [A horizontal edge](MixedFarStripTargets.lean) of positive binary length
  $r$ anywhere in the strip forces $P∣r$, hence $L<r^7≤k^7$.
  The remote edge can have any orientation.
* [Any nonzero determinant](MixedFarTargets.lean) $Δ$ of two displacements
  forces $P∣Δ$, hence $L<|Δ|^7≤(2k^2)^7$. Neither edge need be remote.
* Without either witness, the same proof gives $L<2^{28k}$. For this
  last case alone [ordinary pair spacing](MixedJointTargets.lean)
  is sharper. The height at the remote pair's coordinatewise minimum
  is at least $J-k$. If $J≥k+8·6^{7k}/δ$, its precision parameter is
  at least $6^{7k}$, so both normalized offsets satisfy
  [the exclusion test](MixedSpacingTargets.lean).

For a control take $δ=C=1$, $n=H=16k$ and $J=16k^7$. At ternary
base 0 take offsets $(0,0),(k,0)$, and at base $J$ take
$(0,0),(k,k)$. The two individual spacing tests allow these offsets
for large $k$, since $k^7>2k$ and $3^k>2k^7$. The determinant is
$k^2$, so $L=k^7$ passes the determinant bound but fails the horizontal
bound at equality. At $k=100$ even the congruences allow $q=125$
and $P=100$. Check $2^{100}≡3^{100}≡1$ and $2^{50},2^{20}≢1$
modulo 125. These are offset and residue checks only. They give
neither an occurrence nor an explicit starting height.

[Reconstruction](MixedFarRatio.lean) keeps the remote residual
$2^{-5L}$ when reducing. For a vertical pair the powers of 3 differ,
so the multiplier is still nonzero. At the weaker precision $2^{-5k}$
the reduced denominator divides the one shared by the strip.
Write the former as $2^t q≤2^{4k}$ with $q$ odd. At fixed precision
$n≤C'k$, the [grid proof](MixedFar.lean) shifts to $n+t≤(C'+4)L$
without losing precision. The period 1 test excludes $q=1$,
including a pure power of 2 before shifting. The [transfer](MixedFarReturn.lean)
uses the size bound separately at heights $H$ and $J$.

### Counting by determinant layers

Assume the same remote pair as above, with $J≥H$ and
$L=⌊δJ/16⌋$. The [native proof](external/MixedLayersNative.lean)
bounds the number $N$ of distinct signed displacement vectors in
$[-k,k]^2$ witnessed at height at least $H$ across the strip.
For [one cluster](MixedLayerTargets.lean#L40-L49), take a fixed hit
as anchor and subtract its coordinates from every hit including itself.
Then $N$ equals the number of **hit positions**. For several windows
the same vector can occur repeatedly, so the theorem does not bound
the total occurrences. Isolated hits need not create any nonzero vector.

The [explicit bounds](MixedLayerCount.lean) are
* $L N^7 < (24k^2)^7$ if the vectors span two directions.
* $N≤1+⌊2k/(1+⌊\log_{6^7} L⌋)⌋$ if all vectors lie on one line through
  zero, for $L≥1$. At $L=0$ Lean takes the integer logarithm to be
  zero, giving the trivial line bound $1+2k$.

For example, at $k=4096$ and $L=k^{10}$ these give at most 2782 and
1171 respectively, compared with 4097 from one hit per ternary row.
Indeed $6^{42}≤L<6^{49}$, and 2782 is the last integer $N$ satisfying
the strict seventh-power inequality. This compares the bounds and
makes no claim about the starting height or occurrence of a remote pair.

For the [two-direction argument](MixedLayers.lean), choose a shortest
nonzero difference $d$ in the maximum norm, $R=‖d‖_∞≤2k$. For each
vector $v$, $P∣\det(d,v)$ by subtraction. Some determinant is nonzero,
so $P≤2kR$. There are at most $1+4kR/P$ determinant values. In one
layer the differences are parallel to $d$, thus [spaced at least
$R$ in its larger coordinate](MixedLayerAxis.lean). Each layer has
at most $1+2k/R$ points. Consequently $NP≤24k^2$.

For $N≤1$ no spacing is needed. Otherwise in the collinear case,
write $d=(x,y)$ for the same shortest difference. The [modular proof](MixedLayerSpacing.lean)
cancels the common powers of 2 and 3 between displacements. If all
edges are horizontal one may first reset both ternary offsets in each
edge to zero, avoiding cancellation of 3. Otherwise 3 is a unit.
Then $q$ divides $2^{x_+}3^{y_-}-2^{x_-}3^{y_+}$, where
$x_+=\max(x,0)$ and $x_-=\max(-x,0)$, and likewise for $y$.
The terms are unequal by parity after cancellation or, if $x=0$,
by distinct powers of 3. Each lies between 1 and $6^R$. Hence
$P≤q<6^R$ and $(N-1)R≤2k$. With $L<P^7$, this yields the logarithm above.

As a residue check, $q=125$ has $P=100$ and $2^7≡3$. Vectors
$(7,1),(-9,13)$ satisfy the modular relation and have determinant
100. They can be written as offsets from $(9,0)$ to $(16,1)$ and
$(0,13)$. The calculation tests signs and the anchor only.

## A moving-grid obstruction

The [signed integer case](external/SignedGrid.lean) uses the
[uniform grid separation](prime-modulus-race.md#uniform-separation-and-root-limits).
The reduction for fixed rational coefficients is on paper.
In the symmetric test with $S=\{2\}$, denominators $D=q2^n$ with $n→∞$
and $q∣2^P-1$ for $0<P=o(p_n^{1/6}/(\log p_n)^8)$ **cannot** work.
This even ignores all coordinates used only by the denominator form.

First take an integer numerator $a$ written as a sum of at most $t$
nonzero signed integers, whose odd parts have product $2^r$ with $r$ real.
Suppose $|ρ-a/D|2^r≤D^{-ε}$, decreasing $ε$ to at most one.
Since $q≤2^P$ and $P=o(n)$, eventually
$$
 |q2^nρ-a|≤2^{(1-ε/2)n-r}.
$$
By the grid theorem at $δ=ε/8$ we must have $r≤(1-3ε/8)n$.
Write the absolute value of summand $j$ as $2^{v_j}u_j$ with $u_j$ odd.
Its binary digits lie in a single interval of length
$1+⌊\log_2 u_j⌋$ starting at bit $v_j$ counted from the right.
All intervals together use at most $r+t$ positions.

Consider only bits in
$$
 [\max(0,⌈(1-ε/2)n-r⌉),\;⌊(1-ε/8)n⌋).
$$
After removing all summand intervals at least $εn/4-t-2$ positions
remain, in at most $t+1$ gaps. Pick a gap $[u,v)$ of length $≥cn$
for a fixed $c>0$. Summands above the gap are multiples of $2^v$.
Those below have absolute value $<2^u$. Thus, regardless of signs,
$$
 \|q2^{n-v}ρ\|≤(t+1)2^{u-v}.
$$
Here $εn/8≤n-v≤n$. The prime number theorem gives
$p_{n-v}\asymp p_n$ uniformly on this range, so the same small-order
hypothesis applies at $n-v$. The last display contradicts the grid
theorem there at $δ=c/2$.

For a fixed rational numerator form clear its denominators by a fixed
integer $d=2^j d'$ with $d'$ odd. This replaces $n$ by $n+j$ and $q$
by $d'q$. A valid period for $d'q$ is $Pφ(d')d'$ since
$2^{Pφ(d')}-1$ is divisible by both $q$ and $d'$ and the geometric
sum of $d'$ powers is divisible by $d'$. Each numerator coefficient
costs at most a fixed factor in the odd-part product. Drop terms with
zero coefficient, and absorb all fixed factors by decreasing $ε$.
This proves the assertion even for shared coordinates.

A [finite version](SignedGridTargets.lean) can avoid partitioning
the bits. Suppose $\|q2^kρ\|≥λ$ for $N≤k≤n$ and $0<λ≤1$.
For $a=\sum u_i2^{v_i}$ let $E=|q2^nρ-a|$. A smallest $v_i$ gives
$E≥λ2^{\min(v_i,n-N)}$ by exact division of all terms.
If $v_i<n-N$, removing that term raises the error to at most
$E(2/λ)|u_i|$. Otherwise the full residual already exceeds or equals
$λ2^{n-N}$. Induction gives
$E(2/λ)^t\prod|u_i|≥λ2^{n-N}$ even when the empty sum is reached.
The [formal proof](SignedGrid.lean#L64-L102) takes
$c=\min(1,ε/(2(t+3)))$, $N=⌊cn⌋$ and $λ=2^{-N}$.
[Uniform cutoff control](SignedGridScale.lean#L51-L72) gives the needed
distance at every $N≤k≤n$ and eventually $q≤2^P≤2^N$.
Since $3N+(N+1)t<εn$ eventually, the finite bound yields
$$
 |ρ-a/D|∏_i |u_i|≥2^{-3N-(N+1)t}>D^{-ε}.
$$
The [statement](SignedGridTargets.lean#L22-L32) allows signed cores of
any size and repeated shifts. Its proof on the prepared 4.33 pin is
unconditional. The portable implication on 4.36 takes proportional
grid separation as input.

The argument relies on paying for the whole odd core. Including $3$
or $5$ in $S$ lets a single term occupy many binary positions at unit
cost. Neither the mixed difference nor the product prefix test above
is excluded by this obstruction.

## Exact check

Run `python3 -I -B research/check-mixed-powers.py`. For each of
10,584,064 pairs with $n,m≥1$ and $h≤4096$, the script bounds the
largest integer $b$ for which $\|(2^n-3^m)ρ\|<2^{-b}$, using 4,224
fresh prime digits. It truncates both phases to 64 fractional bits,
bounding the resulting circular distance error by two units in the
last place. Ambiguous tests use the full interval. For $n,m≤32$ both
methods are checked.

| Test $tb≥h$ | Count | Last height | $(n,m,b)$ there |
|---:|---:|---:|---:|
| 4 | 48 | 45 | (9,28,12) |
| 10 | 359 | 108 | (108,2,11) |
| 20 | 1,465 | 313 | (224,197,19) |
| 100 | 37,606 | 2,272 | (1087,1433,23) |

The test rounds $h/t$ **up** to a whole number of bits.
For a hand check, $2^8-3^2=247$. The first twenty digits give
$734422<2^{20}ρ<734423$, so $-1414<2^{20}(247ρ-173)<-1167$.
As $1024<1167<1414<2048$, the depth is exactly nine.

A separate [prefix check](check-mixed-prefix.py) tests every
$3^m5^k$ with $m,k≥0$, $m+k>0$ and binary length $n≤4096$.
The omitted product one gives the trivial one-bit match.
Run `python3 -I -B research/check-mixed-prefix.py`. Among 2,281,582
products only $5=101_2$ matches all $n$ bits. The longest common
prefix has 24 bits at $(n,m,k)=(535,242,65)$.
Even a fixed positive proportion of leading bits matching infinitely
often would suffice. For $n$-bit products agreeing with the first
$L$ bits of $ρ$, the absolute error after division by $2^n$ is
$<2^{-L}$ and both coordinates have $W=1$ with $S=\{2,3,5\}$.
