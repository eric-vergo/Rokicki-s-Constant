# A power lower bound from prime moduli

Authors: Eric Vergo, OpenAI Codex.

**Closed on the prepared Lean 4.33 pin.** For the original constant $ρ$,
write $D=2^nq$ with $q$ odd. For every sufficiently large $D$ and
reduced $a/D$ with $|ρ-a/D|<D^{-2}$ the argument gives
$$
 q \gg \frac{(\log D)^{1/6}}{(\log\log D)^8}.
$$
In particular $q/(\log D)^γ→∞$ along these approximations for each
$γ<1/6$. This is a lower bound on every such denominator. It leaves
open whether $q≤D^{1-ε}$ occurs infinitely often for some fixed $ε>0$.

The [half-variance argument](prime-race-lower-bound.md) has a different
normalization and range. Here the aim is to force a large excursion
even after subtracting any possible periodic drift. It suffices to
retain a logarithmically small fraction of the diagonal.

## The test on a single shell

Take $X=p_n$, $Z=p_{2n}$ with $p_0=3$, $I=[X,Z)$, $L=\log X$ and
$H=⌊X^{1/3}/L^{13}⌋$. There are exactly $n$ primes in $I$.
By the prime number theorem $Z∼2X$, $n∼X/L$. Write $s(p)=χ_4(p)$,
equal to $1$ on $1\bmod4$ and $-1$ on $3\bmod4$. The fixed-modulus
prime number theorem gives $\sum_{p∈I}s(p)=o(n)$, with no rate required.

Let $\mathcal P$ be the primes $H<\ell≤2H$. For large $X$, these are odd,
all smaller than $X$. Put
$$
 λ_\ell(k)=\frac{1-\ell\,\mathbf1_{\ell\mid k}}{\ell-1},\quad
 λ=\sum_{\ell∈\mathcal P}λ_\ell,\qquad
 A=\sum_{\ell∈\mathcal P}\frac1{\ell-1}\asymp 1/L .
$$
The last estimate follows from the ordinary prime number theorem.
For arbitrary real $|m|≤1$ define two finitely supported complex sequences
$$
 f(p)=i(s(p)-m)\quad(p\text{ prime in }I),\qquad
 g(k)=i^k λ(k)\quad(X-H≤k<Z+H)
$$
and set both to zero elsewhere. For $Wu(x)=\sum_{x-H<k≤x}u(k)$
sum all inner products over $x∈ℤ$. Expanding the real mixed product
$M=\Re\sum_x\overline{Wf(x)}Wg(x)$ gives
$$
 M=\sum_{p∈I}(1-ms(p))\sum_{|h|<H} K(h)λ(p+h),\qquad
 K(h)=(H-|h|)\cos(\pi h/2).
$$
Throughout, sums indexed by $p$ are over primes. Indeed $i^p=i s(p)$,
and the overlap of the two length-$H$ windows has exactly $H-|h|$
translates. Extending the **test** on both sides ensures that every
signed shift uses the very same primes in $I$. The zero-shift term is
exactly $H A\sum_{p∈I}(1-ms(p))∼HAn$, uniformly in $m$.

## Cancellation in the shifts

For $0<|h|<H$ character orthogonality modulo the prime $\ell$ gives
$$
 λ_\ell(p+h)=-\frac1{(\ell-1)^2}
 -\frac{\ell}{(\ell-1)^2}\sum_{\chi\ne1\bmod\ell}
       \chi(p)\overline{\chi(-h)} .
$$
The constant contributes $O(Hn\sum_\ell(\ell-1)^{-2})=o(HAn)$,
since $\sum_{|h|<H}K(h)=|\sum_{j=0}^{H-1}i^j|^2≤2$, and one removes
$K(0)=H$ here.

For every nonprincipal $\chi$ modulo $\ell$,
$$
 \left|\sum_{|h|<H}K(h)\overline{\chi(-h)}\right|≤H\sqrt\ell.
$$
The included term at zero vanishes. To see the bound, set
$e(t)=\exp(2\pi i t)$ and $F(t)=|\sum_{j=0}^{H-1}e(jt)|^2$.
The discrete Fourier coefficients of the function $h↦\overline{\chi(-h)}$
on $ℤ/\ell$ have modulus $1/\sqrt\ell$ at nonzero frequencies and zero
at zero. Indeed multiplication permutes all nonzero frequencies up to
unit phases, and Parseval gives the sum of their squared moduli as
$(\ell-1)/\ell$. For either sign,
$$
 \sum_{a\bmod\ell}F(a/\ell\pm1/4)=\ell H.
$$
Only equal pairs of the $H$ indices are congruent modulo $\ell$.
Fourier inversion, nonnegativity of $F$ and the average of the two
quarter twists give the bound. This argument counts all integer
shifts with their multiplicities, including when $2H>\ell$.

Here is an equivalent elementary argument without additive characters.
For $a,b∈\mathbf F_\ell$,
$$
 \sum_x\chi(x-a)\overline{\chi(x-b)}
   =\ell\,\mathbf1_{a=b}-1.
$$
The diagonal follows by counting nonzero residues. For $a≠b$ put $t=x-b$.
The permutation $t↦1+(b-a)t^{-1}$, with $0^{-1}=0$, gives a complete
nonprincipal character sum. At $t=0$ the original product contributes
zero instead of $\chi(1)=1$, giving the correction. Consequently the
matrix $C_{x,a}=\chi(x-a)$ satisfies
$\|Cz\|_2^2=\ell\|z\|_2^2-|\sum_a z_a|^2$. For the two vectors with
entries $(±i)^j$ on $0≤j<H$ and zero elsewhere, each quadratic form
has absolute value at most $H\sqrt\ell$ by Cauchy–Schwarz. Averaging
the two forms supplies the cosine factor. Replacing the character by
its conjugate and reflecting the argument does not affect the bound.

## The only character mean needed

Use [Akbary and Hambrook, Theorem 1.2 (1.1), p. 2](https://www.cs.uleth.ca/~akbary/EBVT-Final.pdf#page=2)
or [arXiv v2](https://arxiv.org/pdf/1309.2730v2#page=2).
For $U≥4$ the sum over primitive characters of conductor $d≤Q$ of
$\max_{y≤U}|\sum_{k≤y}\Lambda(k)\chi(k)|$, weighted by $d/φ(d)$, is
$$
 \ll (U+U^{1/2}Q^2+U^{2/3}Q^{3/2}+U^{5/6}Q)(\log U)^{7/2}.
$$
Take $U=Z$ and $Q=8H$. All nonprincipal characters modulo the prime
$\ell$ are primitive. Their products with $χ_4$ are primitive of
conductor $4\ell$ by the Chinese remainder theorem, since the two
factors have coprime conductors and neither descends. Both lists
together have no repetitions. The weights $d/φ(d)$ are at least one.
This is why the centered term also has a large-conductor estimate.

For any of these characters, denote the displayed maximum by $B_\chi$.
Removing prime powers costs $O(\sqrt X L^2)$ uniformly in the endpoint
by counting bases and exponents. Partial summation with $1/\log t$ on
$[X,Z)$ gives
$$
 \left|\sum_{p∈I}\chi(p)\right|
 \ll B_\chi/L+\sqrt X L .
$$
The two endpoints are differences of sums up to $Z-1$ and $X-1$.
There are $O(H^2)$ characters. Combining the Fourier bound with
$\ell/(\ell-1)^2\ll1/H$ therefore bounds the nonconstant error in
$M/H$ uniformly for $|m|≤1$ by
$$
 \ll \left(\frac X{\sqrt H}+\sqrt X H^{3/2}
       +X^{2/3}H+X^{5/6}\sqrt H\right)L^{5/2}
       +\sqrt X H^{3/2}L.
$$
At the stated width, the five terms are respectively of orders
$X^{5/6}L^9$, $X L^{-17}$, $X L^{-21/2}$,
$X L^{-4}$ and $X L^{-37/2}$. All are $o(nA)$ since $nA\asymp X/L^2$.
Thus $M∼HnA$ uniformly. For the simpler choice $H=⌊X^a⌋$,
every fixed $0<a<1/3$ works with power savings. At $a=1/3$ the
second, third and fourth terms all lose their power saving.
This threshold for $a$ persists even if the $U^{5/6}Q$ term is
improved, due to the $U^{1/2}Q^2$ term. It is a limit of the estimates
used here, not an upper bound for the true period.

Alternatively [Vaughan, Basic Mean Value Theorem, p. 5](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=5)
bounds the identical weighted mean by
$(U+U^{5/6}Q+U^{1/2}Q^2)\log^5(UQ)$. This also works at our width.
The corresponding first, fourth and second terms above have an extra
factor $L^{3/2}$, so the largest is $O(X L^{-5/2})=o(nA)$.
Using the thirteenth power in the width keeps this margin.

## Norm and period

In the test square, each shift has an integer interval of length
$J_h=Z-X+2H-|h|$. For any pair $\ell,r$ the sum of
$λ_\ell(k)λ_r(k+h)$ over this interval equals $J_h$ times its
complete-period average plus $O(1)$ uniformly. Expand the two
divisibility indicators. Each coefficient is bounded, and the
intersection is empty or one progression modulo the least common multiple.
The average is zero for distinct primes by the Chinese remainder theorem.
For equal primes it is $1/(\ell-1)$ at zero and $-1/(\ell-1)^2$
otherwise, since $|h|<H<\ell$. Using absolute values gives
$$
 \sum_x |Wg(x)|^2\ll X H A +
 X H^2\sum_{\ell∈\mathcal P}(\ell-1)^{-2}+H^2|\mathcal P|^2
 \ll X H A .
$$
Here $H/(\ell-1)≤1$ and $H^4\ll XH/L$. Cauchy–Schwarz now gives
$\sum_x|Wf(x)|^2\gg HX/L^3$. There are $O(X)$ possible translates,
so one consecutive segment of primes in $I$ has
$$
 \left|\sum(s(p)-m)\right|\gg \sqrt H/L^{3/2}
 \gg X^{1/6}/L^8.
$$
This holds for each $m$, allowing the segment to depend on $m$.
If the shell is periodic with period $P≤n$, set $m$ to the mean of
one full period. Every consecutive $P$ signs then have centered sum
zero. Each segment leaves fewer than $P$ terms, of absolute value at
most two each. Thus $P\gg X^{1/6}/L^8$.

## Digit periods and doubling orders

The [digit theorem](PowerOrderTargets.lean#L13-L16) uses zero-based
odd primes $p_0=3$ and digits $b_i=1_{p_i≡3\bmod4}$. For every sufficiently
large $n$ and **every** positive $P$ such that $b_{n+i+P}=b_{n+i}$ whenever
$0≤i<i+P<n$,
$$
 p_n^{1/6}≤256(\log p_n)^8 P.
$$
No complete last copy is required. The result depends only on the bits,
with normalization taken from the actual primes. Thus it also holds for
the modulo-four reading of a [replacement sequence](gap-sparse-model.md)
that preserves the residues at every index. Its weighted sum of entries
can be rational. The denominator conclusions concern $ρ$ itself.

For $D=2^nq$, the [dyadic case](ShellScale.lean) is eventually excluded.
When $q>1$, the [matched periodic block](RootGridPrefix.lean)
starts at index $n$ and covers $⌊\log_2 D⌋≥n$ bits. Take **any** positive
$P$ with $q∣2^P-1$. Then $\log D≤n+P$. If $P>n$ this alone gives
the bound below. Otherwise $n\asymp\log D$ and the digit theorem gives
$$
 P \gg (\log D)^{1/6}/(\log\log D)^8.
$$
The [order theorem](PowerOrder.lean) uses elementary polynomial bounds
on $p_n$. The [arbitrary-denominator test](#arbitrary-denominators-and-two-sided-weights)
sharpens $8$ to $47/6$ using the growth of $p_n$.
The least such $P$ is at most $q$, so the same estimate applies to $q$,
including for ordinary convergents by strict quadratic approximation.

For example no sufficiently large $D_j=2^{j^7}(2^j-1)$ admits a reduced
quadratic-quality approximation. Here $P=j$ while the lower bound grows
like $j^{7/6}/(\log j)^8$. This works for any odd part dividing $2^j-1$.
Having just one factor dividing $2^j-1$ would not control the full order.
For even $j$ the word consisting of $j/2$ zeros followed by $j/2$ ones
is balanced, so imbalance alone cannot exclude all such periodic words.

## Arbitrary denominators and two-sided weights

Let $D=2^nq$ with $q$ odd. Fix $ε>0$. For all sufficiently large
$D$, **every** $a∈ℤ$ satisfying $|ρ-a/D|≤D^{-1-ε}$ has $q>1$ and
$$
 P\gg_ε (\log D)^{1/6}/(\log\log D)^{47/6}
 \qquad(P≥1,\ q∣2^P-1).
$$
This uses the [uniform grid rate](PowerRateTargets.lean) for the
denominator as written, with no reduction. If $P>n$, $\log D≤n+P$
already suffices. Otherwise $\log D≤2n$, so the grid rate forces
$p_n^{1/6}≤C_ε(\log p_n)^8P$. The [prime-index bounds](WideOrderScale.lean)
give $n\log p_n≤2p_n$ and $\log p_n≤4\log\log D$. Multiplying
$\log D≤2n$ by $\log p_n$ before taking sixth roots saves exactly
$1/6$ in the logarithmic exponent. At $q=1$, $P=1$ would contradict
the [resulting inequality](WideOrder.lean).

For $a≠0$, put $T=2^{v_2(|a|)}$ and $R=|Dρ-a|q/T$.
Common scaling by $g≥1$ multiplies $R$ by the square of the odd
part of $g$. The [two-coordinate proof](WeightedResidual.lean)
gives $R>D^{-η}$ eventually for any algebraic irrational in place of
$ρ$, each fixed $η>0$ and all $1≤a≤D$. Thus it would suffice to find
[arbitrarily large](WideOrderTargets.lean) $D$ and $a≠0$ with
$$
 |ρ-a/D|≤D^{-1-ε},\qquad q≤T D^{ε-η}
$$
for **fixed** $ε,η>0$. The first inequality forces $1≤a≤D$ eventually.
Together they give $R≤D^{-η}$. Scaling cannot improve this residual
test. For a reduced presentation with $1≤a≤D$, either $T=1$ or $q=D$,
so [a residual hit alone](ResidualOrder.lean) forces the order bound at
exponent $η$. The sufficient test itself needs no coprimality.

For $ε>1$ the weight budget holds automatically on choosing
$η=(ε-1)/2$. For $0<ε≤1$ a quadratic error alone need not supply the
saving. The first eight odd primes $3,5,7,11,13,17,19,23$ give
$179/256≤ρ≤180/256$. Thus [the fraction $5/7$](FiveSevenths.lean)
has error below $1/49$ and $1/2<R<1$, but $7>7^{1-η}$ for every
$η>0$. This checks the distinction at $ε=1$ without testing an
asymptotic cutoff. Arbitrarily large qualifying denominators remain open.

## Uniform separation and root limits

Fix $δ>0$, $k=⌊δn⌋$, $K=\max(1,4/δ)$ and $C_δ=256K^2$.
The [proportional version](ProportionalGrid.lean) gives the same
digit-period inequality on $[n,n+k)$ with $C_δ$ in place of 256.
It uses $Z=\min(2X,p_{n+k})$ and needs no second-order prime count.
If the index cutoff wins, the sum of $k$ consecutive signs is $o(n)$
by subtraction of two balanced prefixes. Thus the centered count
$\sum_{X≤p<Z}(1-mχ_4(p))$ is at least $δn/4$ uniformly for $|m|≤1$.
Since $n≥X/(2\log X)$ eventually, [both cutoffs](ProportionalDensity.lean)
give at least $X/(2K\log X)$. The [error estimate](PowerScale.lean)
absorbs a fixed $K^2$ and [Cauchy–Schwarz](PowerExcursion.lean) costs
$K^3$ in the squared excursion. The choice of $C_δ$ uses $K^3≤K^4$.

For every sufficiently large $n$, simultaneously for all $q,P≥1$ with
$q∣2^P-1$ and $C_δ(\log p_n)^8 P<p_n^{1/6}$, every integer $a$ satisfies
$$
 |q2^nρ-a|≥2^{-k}.
$$
The [finite implication](PowerGrid.lean) uses no reduction.
If $q∤a$, every $2^j a/q$ has distance at least $1/q$ from every
integer, since $q$ is odd. Smaller scaled error would preserve all
$k$ floors for $1≤j≤k$ and hence the $P$-periodic bits. If $q∣a$,
the sign of the error would force either $k$ zeros or $k$ ones, also
$P$-periodic. For example $y=1/3±1/96$ gives $|3y-1|=1/32<2^{-4}$
and $⌊16y⌋=5$ on either side, the four bits $0101$.

Write $D_n(q)=\min_{a∈ℤ}|ρ-a/(q2^n)|$. The [Lean definition](PowerRateTargets.lean#L13-L14)
uses $a=\operatorname{round}(q2^nρ)$, which minimizes this error by
`round_le` after dividing by $q2^n$. For each $ε>0$ choose $δ=ε/2$
and use the stricter constant $B=\max(C_δ,4/ε)$. Then $P<εn/2$ eventually
by $p_n≤2n\log p_n$, $\log p_n≥1$ and $p_n^{1/6}≤p_n$.
Since $q≤2^P$ and $k+P<εn$, the [absolute error](PowerRate.lean) satisfies
$$
 (q2^n)^{-(1+ε)}≤2^{-(1+ε)n}<D_n(q)≤1/(2q2^n).
$$
Thus the restricted exponent is one. The upper bound follows by
rounding and is strictly smaller than $1/(q2^n)$ at every grid. The lower bound excludes
every larger fixed exponent eventually on the stated family.

The [root limits](external/PowerRate.lean#L12-L19) concern the absolute
error $D_n(q)$, before multiplication by $q2^n$. Its $n$th root tends to
$1/2$ whenever $q=q_n≥1$ eventually admits a positive period
$P_n=o(p_n^{1/6}/(\log p_n)^8)$. For example $q_n=2^{⌊n^{1/8}⌋}-1$
works. All fixed multipliers are covered, since for $q=2^j r$ with
$r$ odd, $D_n(q)=D_{n+j}(r)$ and $(n+j)/n→1$. This rules out a range
of exceptional approximations without producing the infinite family
needed for [Ridout](verified-program.md#approximations-to-the-original-value).

## Finite check

Take $n=3$, $I=[11,19)$, $H=4$, $m=1/3$ and the single test prime
$\ell=5$ to check one summand. The signs on $11,13,17$ are $-1,1,1$.
The test support is $[7,23)$. The inner sums
$4λ(p)-2λ(p-2)-2λ(p+2)$ are $0,5/2,5/2$, giving $M=10/3$,
including zero-shift contribution $8/3$. The two squared norms
are $64/9$ and $77/4$. With the Lean convention below the mixed product
and first norm are unchanged. The second squared norm is $375/16$,
summing over left endpoints $0,…,18$ with the untruncated test function.
These finite identities do not test an asymptotic estimate.

Run `python3 -I -B research/check-prime-modulus-race.py` for
the single-prime fixture and 105 further exact rational cases, including fifteen with all primes $H<\ell≤2H$,
and cyclotomic checks of Gauss magnitudes and both shifted Fourier sums.
For example $[41,89)$, $H=6$, $\ell=7,11$ and $m=1/3$ give
$766/45=96/5+136/75-898/225$ for the mixed product, split into its
diagonal, constant off-diagonal and character contribution.

## Verification boundary

The [exponential-width proof](prime-race-lower-bound.md#choosing-a-smaller-cutoff)
uses different tests. Its formal implication does not verify this power
bound. The [finite completion](PrimeCompletion.lean#L77-L84) does hold
on 4.36 for each complex nonprincipal character at prime level and every
$H≤\ell$. Its [pair sum](PrimeCompletionTargets.lean#L15-L29) includes
the entire signed triangle, without assuming $2H≤\ell$.

The [portable mean](PrimitiveMeanTargets.lean) and its
[4.33 proof](external/PrimitiveMean.lean) remove the factor $d/φ(d)≥1$.
The Apache-2.0 [FormalPantheon theorem](https://github.com/frenzymath/FormalPantheon/blob/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1/BoundedGaps/BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanEquationOneOne.lean#L144)
has $4≤U$, $Q≤\sqrt U$ and natural endpoints $2≤y≤U$. These suffice
since $Q=8H≤\sqrt Z$ eventually. Its source package declares Lean 4.32.
The prepared 4.33 BoundedGaps build has the same source for the main
theorem. The [manifest](primitive-mean-sources.sha256) pins all 95
transitive project sources, including nine files with proof-only changes
to local instances, supremum bounds and an interval-sum proof by induction.
The checked adapter imports compiled dependencies. It does not rebuild
them from the manifest or import any 4.33 artifact into 4.36.

The [interval transfer](PrimeTwist.lean) bounds each unweighted prime
sum by $(2B_\chi+2\sqrt Z\log Z)/\log X$ via the mathlib inequality
$\psi(Z)-\vartheta(Z)≤2\sqrt Z\log Z$ and finite summation by parts.
The [resulting mean](PrimeTwistTargets.lean) pays this remainder at most
$Q^2$ times. The [4.33 application](external/PrimeTwistMean.lean)
uses the checked primitive-mean adapter. The [kernel bound](PrimeKernelLower.lean)
then handles both primitive families at levels $\ell$ and $4\ell$.

Lean uses $X=p_n$, $Z=2X≤p_{2n}$ eventually by the
[dyadic prime deficit](external/DyadicPrimeDeficit.lean).
The [windows](PrimeWindowTargets.lean) are $[x,x+H)$ for $0≤x<Z$.
Each prime of $[X,Z)$ appears at exactly $H$ offsets since $H≤X$.
The test extends over each whole window even if some integers fall
outside the prime shell. The [norm estimate](PrimeProbe.lean) is
$2ZHA+8H^2|\mathcal P|^2$. The [excursion](PowerExcursion.lean)
gives $X^{1/3}≤2048(\log X)^{16}$ times the squared centered sum for
some window, separately for each $|m|≤1$. The [period transfer](CenteredPeriod.lean)
uses $m=P^{-1}\sum_{i<P}(1-2b_{n+i})$ and subtracts two prefixes,
each of discrepancy at most $2P$. The portable [order implication](PowerDenominator.lean#L34-L39)
uses the kernel bound and divergence of $2π(x)-π(2x)$. Both are discharged
in the [four closed proofs](external/PowerDenominator.lean#L13-L24).

Run `bash research/check-prime-modulus-race.sh` for the portable 4.36 components
and `bash research/check-primitive-mean.sh` for the prepared 4.33 application.
