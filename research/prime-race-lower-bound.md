# A lower bound for the short prime race

For $X$ an integer, take the $N=π(X)-1$ odd primes up to and including
$X$. Sum over all integer translates, with zero extension outside this
sample. For each fixed $A>0$ the claim is
$$
 \liminf_{X→∞}\ \min_{1≤H≤(\log X)^A}
 \frac{1}{HN}\sum_{x∈ℤ}\left(\sum_{x-H<p≤x,\ 2<p≤X} χ_4(p)\right)^2
 ≥\tfrac12,
$$
where $H$ is an integer and $χ_4$ is $+1$ on residue one and $-1$ on
residue three modulo four. In particular this applies to every fixed
$B$ in the [smoothed moment criterion](marked-prime-moments.md#the-short-prime-race)
by taking $X$ the last sampled prime and $A>1$. It gives
$\liminf T_0/(HN)≥-1/4$. Pair equidistribution remains open.

This is a mathematical argument. The analytic inputs are the prime number
theorem and Bombieri–Vinogradov. No assumption on zeros or prime pairs is
needed. The underlying divisor approximation is classical. No priority
claim is intended.

## A finite comparison

Fix $0<θ<1/2$ and set $R=⌊X^θ⌋$. Use the divisor sum of
[Goldston and Yıldırım, p. 1, (1.1)](https://arxiv.org/pdf/math/0412366#page=1),
written with Ramanujan sums
$$
 c_r(n)=\sum_{d∣r,\ d∣n}dμ(r/d),\qquad
 L(n)=\sum_{r≤R}\frac{μ(r)}{φ(r)}c_r(n)
     =\sum_{d≤R,\ d∣n}a_d,
 \qquad
 a_d=dμ(d)\sum_{r≤R,\ d∣r}\frac{μ^2(r)}{φ(r)}.
$$
Define $P(n)$ as the odd-prime indicator. On $1≤n≤X$ modulate
**both** $P(n)$ and $L(n)$ by $i^n$, then extend by zero. Write
$U,V$ for their respective sums on $(x-H,x]$. Since $i^p=iχ_4(p)$
for odd primes, $\|U\|^2=E(H)$ exactly. The test sequence retains
even arguments. For $F=P,L$ put
$$
 C_F(h)=\sum_{1≤n,n+h≤X} F(n)L(n+h),\qquad
 W(C)=\sum_{|h|<H}(H-|h|)\cos(πh/2) C(h).
$$
Counting common translates gives $\Re⟨U,V⟩=W(C_P)$ and
$\|V\|^2=W(C_L)$. Both signs of $h$ occur, with no symmetry
assumption on $C_P$. Thus $E(H)W(C_L)≥W(C_P)^2$.

## Two approximations with the same main term

Set $S_R(h)=\sum_{r≤R} μ^2(r)c_r(h)/φ^2(r)$. For every fixed $D>0$,
uniformly for $|h|<H$,
$$
 C_P(h)=π(X)S_R(h)+O_{A,D,θ}(X/\log^D X),\qquad
 C_L(h)=X S_R(h)+O_{A,D,θ}(X/\log^D X).
$$

Here are elementary coefficient estimates used in both bounds. Write
$G(Y)=\sum_{r≤Y}μ^2(r)/φ(r)=\log Y+O(1)$ for $Y≥1$. Indeed this
summand is the Dirichlet convolution of $1/n$ with the multiplicative
function $g$ given by $g(p)=-g(p^2)=1/(p(p-1))$ and $g(p^j)=0$ for
$j≥3$. Then $\sum g=1$ and $\sum |g(n)|\log(2n)<∞$ by the Euler
product, so harmonic summation gives the estimate. Consequently
$|a_d|≤dG(R)/φ(d)≪\log^2(2R)$ since
$d/φ(d)=\sum_{b∣d}μ^2(b)/φ(b)$ and squarefree multiples split into
coprime factors.

* For $C_P$ count primes $p≤X$ in residue $-h$ modulo $d$. Using the
  full prime interval instead of the overlap and including 2 costs
  $O((H+1)R\log^2(2R))$ in total. If $(h,d)>1$, there is at most one
  such prime for that modulus. For coprime residues use
  [Bombieri–Vinogradov in the form of Maynard, pp. 1–2, (1.3)](https://arxiv.org/pdf/1311.4600#page=1).
  The sum over $d≤R$ of maximum errors from $π(X)/φ(d)$ is
  $O(X/\log^{D+3}X)$, absorbing the coefficient bound. For squarefree
  $r$, the resulting inner factor is
  $\sum_{d∣r,(d,h)=1}dμ(d)/φ(d)=c_r(h)/φ(r)$.
  Indeed a prime divisor $p$ of $r$ contributes one if $p∣h$ and
  $-1/(p-1)$ otherwise. This also treats $h=0$.
* For $C_L$, each pair $d,e$ imposes the congruences $d∣n$, $e∣n+h$.
  Its count differs from $X$ times its complete-period mean by
  $O(1+H)$, including the interval edges. The total error is
  $O((1+H)R^2\log^4(2R))$, admissible because $2θ<1$. By linearity
  the mean is computed in the Ramanujan expansion. For squarefree
  $r,s$, the mean of $c_r(n)c_s(n+h)$ over one common period is zero
  unless $r=s$, when it is $c_r(h)$. Indeed by the Chinese remainder
  theorem one can average separately at each prime, where
  $c_p(n)=p\mathbf 1_{p∣n}-1$ has mean zero and its shifted product
  has mean $c_p(h)$.

## The alternating sum

The diagonal $S_R(0)=G(R)$ is of size $\log R$. Odd shifts have
zero real weight. On even shifts, for every $t≥1$,
$$
 \left|\sum_{1≤j≤t}(-1)^j S_R(2j)\right|
 ≤ \sum_{d≤2t}\frac{d}{φ^2(d)}\sum_{m≥1}\frac{1}{φ^2(m)}
 ≪ \log(2t).
$$
In the divisor formula for $c_r(2j)$ only squarefree $r$ occur.
For $d∣r$, the condition $d∣2j$ is that $j$ is a multiple of the
**odd** number $d/(d,2)$. The alternating sum over these multiples
has magnitude at most one and is empty for $d>2t$. Now write $r=dm$
with $(d,m)=1$. The second series converges by the bound on
$m/φ(m)$ above. For the first, expand $(d/φ(d))^2=\sum_{b∣d} f(b)$
where $f$ is multiplicative, supported on squarefree numbers, with
$f(p)=(p/(p-1))^2-1$. Then $\sum f(b)/b<∞$, so summing with weight
$1/d$ gives the stated logarithm.

Summing these partial sums with triangular weights gives
$W(S_R)=H(\log R+O(\log(2H)))$, uniformly including $H=1$.
Each approximation costs at most $O(H^2 X/\log^D X)$ after weighting.
Choose $D>A+2$. Since $π(X)∼X/\log X$ and $\log(2H)=o(\log X)$,
$$
 W(C_P)∼π(X)H\log R,\qquad W(C_L)∼XH\log R.
$$
Cauchy–Schwarz now gives $E(H)/(HN)≥θ+o(1)$ uniformly at fixed $θ$.
Take the lower limit first and then let $θ$ increase to $1/2$.

## Localizing to a shell

The same argument holds on any interval of integers $(Y,Z]$ with
$0≤Y<Z≪X$ and $M=Z-Y≫X$. Count the $N$ odd primes in that interval.
All implicit bounds can depend on the two fixed comparison constants.
Restrict **both** sequences before taking the translated sums. The
overlap at shift $h$ loses at most $|h|$ integers, the divisor-square
main factor becomes $M$, and the mixed main factor is $N$.
For the last statement one can subtract the two prime counts in a
progression, replacing $π(Z)-π(Y)$ by $N$ at a cost of at most one per
modulus. At each endpoint $U=Y,Z$, if $U≥X/\log^{D+5} X$, use
Bombieri–Vinogradov at $U$ with exponent strictly between $θ$ and $1/2$.
Otherwise use the elementary bound
$\sum_{d≤R}(U/d+1+U/φ(d))≪U\log^2(2R)+R$ before the coefficient
factor. The prime number theorem gives $N∼M/\log X$.
Thus the same half bound holds, in particular for any fixed
$0≤a<b$ on $aX<p≤bX$.

For the exact index shell $[n,2n)$ choose $X=Z=p_{2n-1}$ and
$Y=p_{n-1}$ with odd primes numbered from zero, so $N=n$.
Then $Y/Z→1/2$ and $\log X∼\log n$ by the prime number theorem.
The width $(⌊\log_2 n⌋+1)^A$ for each fixed natural $A$ is eventually
bounded by $(\log X)^{A+1}$. Thus the
[quarter bound](RaceShellTargets.lean#L22-L25) holds eventually.
At most $M+H$ translates have nonzero lead. For
$H=(⌊\log_2 n⌋+1)^{2A+2}$ one of these has absolute lead
$≫\sqrt{H/\log X}≫(\log n)^{A+1/2}$. Its contributing primes
are consecutive inside the shell, including at either cutoff.
A balanced repeating word of period at most $(\log n)^A$ on the whole
shell would have absolute lead at most its period on every such segment,
since each complete period has zero sum.

## The normalized Lean hypotheses

For either interval, use $u,v$ equal to the real and imaginary parts
of $(N/M)V$, with $M=X$ in the initial case. Write
$$
 w_d=d\sum_{d∣r≤R}\frac{μ^2(r)μ(r/d)}{φ^2(r)},\qquad
 D_N=\frac NM G(R),\qquad
 b_N(k)=\frac NM (w_{2k+1}+w_{4k+2}).
$$
Here $w_d=0$ for $d>R$ and for nonsquarefree $d$. In $S_R(2j)$
the divisors $2k+1,4k+2$ therefore merge into a single condition
$2k+1∣j$. Summing over $0≤t<H$ with $1≤j≤⌊t/2⌋$ gives multiplicity
$H-2j$ for $2j<H$. Hence
$\text{twistedModel}=(N/M)W(S_R)/H$ exactly.
The absolute coefficient sum through $k<H$ is
$O((N/M)\log(2H))=o(1)$ by the divisor estimate above.
The mixed and squared normalized tests each differ from this model by
$o(1)$, and $D_N→θ$. In the initial case $π(X)-N=1$ can equally
be absorbed in the error for $C_P$.

[Lean inputs](RaceLowerBoundTargets.lean#L29-L42) ·
[Conditional implication](RaceLowerBound.lean#L58-L81) ·
[Shell inputs](RaceShellTargets.lean#L27-L42).
The [divisor fold and exact triangular multiplicities](TwistedDivisor.lean),
alternating sum, comparison by squared distance and [shell implication](RaceShell.lean)
are formalized. The [prime-shell test](ShellShiftTargets.lean) uses an explicit
Ramanujan sum and distinguishes the two normalization factors below.
The analytic estimates and wider-window deduction are mathematical
arguments outside Lean.

For an exact check take $X=13$ inclusive, $H=5$, $R=3$, $N=5$.
Then $L(n)=7/2-2\mathbf1_{2∣n}-(3/2)\mathbf1_{3∣n}$. Directly
$E=11$, $W(C_P)=19$, $W(C_L)=579/4$, and $W(S_R)=11/2$.
The energy ratio is $11/25$, illustrating the distinction between a
lower limit and a bound at every sample size. The independent
[finite projection check](check-race-projection.py) runs with
`python3 -I -B research/check-race-projection.py`.

## Other fixed character races

This deduction uses a different test, to avoid interference between
additive frequencies. Let $q$ be fixed and $f$ a complex-valued
function modulo $q$, supported on units, with $\sum_a f(a)=0$.
Define
$$
 D(h)=\frac{1}{φ(q)}\sum_{a\bmod q} f(a)\overline{f(a+h)},
 \qquad c=q/φ(q).
$$
Then on any of the preceding shells, replacing $χ_4$ by $f$ and
using the squared modulus, the lower bound is $D(0)/2$. This is
$1/2$ for any nonprincipal Dirichlet character, including primitive
quadratic signs. The constant is zero only for the zero function.
The denominator can use all primes or only primes coprime to $q$.

To see this, restrict the sums defining $L,S_R,G$ to $(r,q)=1$ and
mark them with a superscript $(q)$. Take the translated sums of
$f(n)P(n)$ and $cf(n)L^{(q)}(n)$, where $P$ now counts all primes.
There is no extra modulation. After division by $N$ for the mixed
coefficient and $M$ for the test square, the common main term is
$$
 cD(h)S_R^{(q)}(h).
$$
For the mixed coefficient, fix $n≡a\pmod q$ in the support of $f$.
A divisor $d$ at $n+h$ is coprime to $q$, so its congruence combines
with $a$ to give one residue modulo $qd$. This residue is reduced
exactly when $(d,h)=1$. Apply Bombieri–Vinogradov with a slightly
larger fixed exponent below one half to cover $qR$. The factor
$1/φ(q)$ is precisely the denominator of $D(h)$. In the test square,
the average over $n\bmod q$ factors out by the Chinese remainder
theorem and equals $D(h)/c$. The two copies of $c$ then give the
stated main term. Remainders change by at most fixed factors.

The mean of $D$ over a period is zero. In the divisor expansion the
partial sum of $D$ over positive multiples of $d$ is therefore
bounded in terms of $q,f$, since $(d,q)=1$. The same applies to
negative shifts. This gives the same logarithmic off-diagonal bound.
For the diagonal, $G^{(q)}(R)=c^{-1}\log R+O_q(1)$ by the earlier
convolution proof with local factors of $g$ at $p∣q$ replaced by
$g(p)=-1/p$, $g(p^j)=0$ for $j≥2$. Thus $c$ cancels, and the real
part comparison yields $θD(0)$ before sending $θ$ to one half.

## Wider windows

For some $η>0$, on the index shell $[n,2n)$ the lower limit is at
least **one third** uniformly for $1≤H≤\exp(η\sqrt{\log n})$.
This uses an additional analytic input. The preceding half bound at
polylogarithmic widths stands separately.

Use [Maynard, *Dense clusters of primes in subsets*, p. 1526](https://compositio.nl/Content/prize2018_maynard.pdf#page=11),
the assertion **between (6.15) and (6.16)** about Hypothesis 1(2).
Fix a sufficiently large constant $k$ and one of the forms $n+h_i$
used in that proof. Translation back to the interval $[x,2x)$ costs
$O_k(1)$ for each modulus, including the change of main term. For some
$c_3>0$, writing $N_x$ for its prime count, we obtain
$$
 \sum_{d≤x^{1/3},\ (d,B)=1}
 \max_{(a,d)=1}
 \left|\#\{x≤p<2x:p≡a\pmod d\}-N_x/φ(d)\right|
 ≪x\exp(-c_3\sqrt{\log x}).
$$
Taking a strict modulus cutoff instead changes the sum by at most
$O(x^{2/3}\log x)$ by elementary counting and the totient bound.
Here $B=1$ or a single prime depending on $x$, with
$B/φ(B)=1+O(1/\log\log x)$. No uniform choice of $B$ over different
intervals is required. We use the actual count, so no conversion from
a logarithmic integral or von Mangoldt weights is needed.

In both divisor expansions choose $R=⌊x^{1/3}⌋$ and omit $r$ sharing
a prime factor with $B$. Every divisor modulus that remains meets
$(d,B)=1$. For $B$ prime, the lost diagonal is at most
$G(R)/(B-1)=o(\log R)$ by (6.15). The alternating estimate is
unchanged because its bound used absolute values on the divisor
coefficients. Even divisors were allowed in that estimate. If $B=2$
the cancellation still works, but a fixed loss of this size would
not give the same diagonal. Equation (6.15) excludes that case for
large $x$.

The mixed product error, divided by $HN_x\log R$, is
$O(H\log^2(2R)\exp(-c_3\sqrt{\log x}))$ plus the endpoint and
noncoprime errors, which cost $O(H(H+1)R\log^2(2R)/x)$.
The test-square relative error is
$O(H(H+1)R^2\log^4(2R)/x)$. All vanish for
$H≤\exp(η\sqrt{\log x})$ with $0<η<c_3$. Since
$\log(2H)=o(\log R)$, the comparison gives the factor $1/3$ on
$[x,2x)$.

Set $x=p_n$, so $π(x)=n+2$. The two-term prime number theorem gives
$2π(x)-π(2x)∼2(\log 2)x/\log^2x$, hence the physical interval
$[x,2x)$ lies inside the index shell in the sense of prime membership,
and $N_x∼n$. Keep only translates fully inside $[x,2x)$. The discarded
ones contributing to its energy number at most $2H$ and each costs
at most $H^2$. The retained translates see exactly the same primes
in the index shell. The $O(H^3)$ loss is $o(Hn)$ and all additional
terms of the shell energy are nonnegative.

Take $H=⌊\exp(η\sqrt{\log n})⌋$. Since $p_{2n}∼2n\log n$,
$$
 \frac{E_{[n,2n)}(H)}{p_{2n}+H}≫\frac{H}{\log n}>
 (2\exp(c\sqrt{\log n}))^2
$$
eventually for any fixed $0<c<η/2$, even after allowing any fixed
positive factor on $H/\log n$. This supplies the
[mean-square hypothesis](RaceShellExcursionTargets.lean#L15-L19)
on paper. A segment lead is the difference of two prefix leads,
so one prefix has absolute lead exceeding $\exp(c\sqrt{\log n})$.
A balanced period of length $P$ bounds every such lead by $P$.
This is the input needed for the [uniform denominator conclusion](ShellExcursionTargets.lean#L17-L29).


## Exact progression inputs for the formal shell theorem

Use the shell of odd prime indices $[n,2n)$. Let $[Y,Z)$ be a physical
interval inside $[p_n,p_{2n})$, with $M=Z-Y$ and $N_x$ primes.
Write $P$ for the entire shell's prime indicator and
$F_d(i)=c\mathbf1_{Y≤i<Z,\ d∣i}$. The two scales are
$$
 c=N_x/M,\qquad w=N_x^2/(nM).
$$
The test is multiplied by $c$. The mixed main coefficient is
$cN_x/n$ and the square main coefficient is $c^2M/n$, both equal
to $w$. These need not equal $c$. For example, at $n=3$ the shell
is $11,13,17$. On $[11,16)$ take $R=B=1$. At shift zero the two
normalized products are $2c/3$ and $5c^2/3$, both $4/15$ for $c=2/5$.

Write $[A,B]_h$ for the average of the two orientations of the product
at shift $h$, summed over both arguments below $p_{2n}$ and divided by
$n$. Lean takes the two exact errors
$$
 E_d(h)=\left|[P,F_d]_h-w\frac{\mathbf1_{(d,h)=1}}{φ(d)}\right|,
 \qquad
 J_{de}(h)=\left|[F_d,F_e]_h-w\frac{\mathbf1_{(d,e)∣h}}{[d,e]}\right|,
$$
where $[d,e]$ is the least common multiple.
With $G=G(R)$ the unrestricted diagonal, the
[unweighted input](MeanProgressionTargets.lean#L13-L31) asks that
$G^2\sum_d E_d(h)$ and $G^4\sum_{d,e}J_{de}(h)$ be bounded by a
common $δ_n$ uniformly for $0≤h≤H$, with $(1+2H)δ_n→0$. Sum over
positive indices through $R$ coprime to $B$. Two additional limits
are $w S_R(0)→θ$ and $|w|\sum_{k<H}|w_{2k+1}+w_{4k+2}|→0$,
where $S_R$ and the coefficients $w_d$ omit moduli meeting $B$.
The conclusion is an eventual lower bound $E/(Hn)>a$ for each $a<θ$.

Here is what is needed to verify these estimates on paper. Write $V$
for the sum over the permitted moduli of the largest absolute errors
of prime counts in reduced classes of $[Y,Z)$ relative to $N_x/φ(d)$.
For each orientation a shift translates the contributing primes
by $h$, costing at most $2h$ endpoints per modulus. Nonreduced
classes have at most one prime. Intersecting two progressions costs
at most $1+h$ integers from the complete-period estimate. Hence
$$
 \sum_d E_d(h)≤\frac cn (V+(2H+1)R),\qquad
 \sum_{d,e}J_{de}(h)≤\frac{c^2}{n}(1+H)R^2.
$$
This accounts even for primes outside the test interval at its edges.
Take $[Y,Z)=[p_n,p_{2n})$ for ordinary Bombieri–Vinogradov, or
$[p_n,2p_n)$ with the exceptional modulus removed for wider windows.
In both applications $N_x∼n$, $M∼n\log n$ and $w∼1/\log n$.
The estimates above then supply the two error bounds. The diagonal
and folded-coefficient limits follow from the earlier divisor estimates.

The formal proofs use [Ramanujan inversion](RamanujanRace.lean),
[reduced residue classes](RaceCorrelation.lean),
[complete-period orthogonality](RaceCorrelationCRT.lean) and the
[absolute coefficient bound](DivisorBudget.lean). They pass through
[uniform shift errors](RaceShift.lean), the [exact window identity](RaceProjection.lean)
and [the actual index shell](ShellShift.lean) to the
[unweighted implication](MeanProgression.lean). The [lattice proof](RaceLattice.lean#L49-L108) and
[prime-count reduction](RacePrimeCount.lean#L152-L178) prove the individual
error bounds, with both endpoints and no coprimality condition on $d,e$.
For example with $d=4,e=6,h=2$ on $[10,30)$ the first position must
lie in $[10,28)$. It can be 16 in the forward direction or 18 in the
reverse direction. The full-window prediction is $20/12$, giving error
$2/3$ in each direction. At shift one both counts vanish.

The [combined theorem](RaceBV.lean#L58-L77) takes the
[ordinary prime-count input and scale limits](RaceBVTargets.lean#L22-L50).
For each sufficiently large shell the physical interval must satisfy
$p_n≤Y$, $0<H≤Y$, $Y+H≤Z≤p_{2n}$. Each permitted modulus has one
nonnegative bound valid for every reduced residue and their sum is at
most $V$. Lean forms $c,w$ from the actual count. It requires
$w S_R(0)→θ$, the vanishing folded-coefficient limit and
$$
 (1+2H)\left(G^2\frac{c}{n}\big(V+(2H+1)R\big)
   +G^4\frac{c^2}{n}(1+H)R^2\right)→0.
$$
The conclusion holds for every $a<θ$ eventually, with no input on
correlations of two primes.

### Choosing a smaller cutoff

The [logarithmic criterion](RaceLogTargets.lean#L13-L35) removes every
Ramanujan estimate from the premises. Write $L=e^2(1+\log R)$.
Keep the same interval conditions and ordinary discrepancy $V$.
Take $R≥1$ and $B=1$ or prime, allowing the choice to depend on $n$.
Require $1/(B-1)→0$ with the fraction defined to be zero for $B=1$,
$w\log R→θ$, $w(1+\log(4H))→0$, and
$$
 (1+2H)\left(L^2\frac{V+(2H+1)R}{n}
       +L^4\frac{(1+H)R^2}{n}\right)→0.
$$
The [proof](RaceLog.lean#L29-L72) obtains the same lower bound
for every $a<θ$ by choosing a cutoff $r≤R$. The [error estimate](RaceLogCost.lean)
uses $c≤1$ and restricts the same discrepancy bounds to fewer moduli.
For the ordinary case take an arbitrarily large fixed power saving in
the logarithm in Bombieri–Vinogradov. For the wider case the main error
is $O(H\log^3 x\exp(-c_3\sqrt{\log x}))$, which still vanishes for
$H≤\exp(η\sqrt{\log n})$ and $0<η<c_3$. These prime estimates and the
scale substitutions remain outside Lean.

To see why the cutoff works, write $g(d)=μ(d)^2/φ(d)$ and
$H_R=\sum_{d≤R}1/d$. The [second moment](DiagonalMass.lean) is at most
$e^2$ by multiplying the prime factors $1+g(p)^2$ and using
$g(p)^2≤2/(p-1)-2/p$. A [convolution bound](MassConvolution.lean)
applied to $1/d$ and $g(d)$ gives $G(R)≤e^2H_R$ and
$\sum_{d≤R}d g(d)^2≤e^4H_R$. Thus the [folded absolute sum](FoldedMass.lean)
is at most $2e^6H_{4H}$, uniformly in $R,B$.

Also [the harmonic sum is at most $G(R)$](HarmonicFloor.lean).
Grouping integers by their squarefree kernel $d$ gives at most
$\prod_{p∣d}\sum_{k≥1}p^{-k}=g(d)$ per group. Lean uses finite sums,
adding one allowed prime at a time. Excluding multiples of a prime $B$
costs at most $G(R)/(B-1)$. Put $u=1-e^2/(B-1)$, taking $u=1$ if
$B=1$. Eventually $u>0$ and $G_B(R)≥u\log R$. The [first cutoff](MassFloor.lean)
reaching $u\log R$ overshoots by at most one because $g(d)≤1$.
The normalized overshoot vanishes since $w→0$. For example at $R=6$,
$H_R=49/20$, $G(R)=13/4$, $G_2(R)=7/4$. The cutoff $r=3$ already
reaches $G_2(r)=3/2$. A fixed $B=2$ illustrates the finite estimate
only, as it fails the reciprocal limit.

The [denominator transfer](RaceDenominator.lean#L17-L60) additionally
assumes $θ>0$ and $H≥\exp(η\sqrt{\log n})$ eventually for some $η>0$.
The [elementary prime bound](RaceGuard.lean) gives
$p_{2n}≤(192/\log 2)n\log n$. Since $H≤p_{2n}$, the mean over all
$p_{2n}+H$ translates eventually exceeds $(2\exp((η/4)\sqrt{\log n}))^2$.
This proves the shell excursion. The generic implication to all denominators in that file takes a
separate macroscopic period law. The next argument dispenses with it.

### One interval for both kinds of period

The [local theorem](LocalRace.lean) uses exactly the logarithmic
criterion, $θ>0$ and the stated lower bound on $H$. Its conclusion
includes all sufficiently large reduced denominators $D$ with
$|ρ-a/D|<D^{-2}$ and all ordinary convergents. The odd part is at
least $\exp(c\sqrt{\log\log D})$ for some $c>0$.

Here is how the same test deals with unbalanced periods.
Eventually $R≥4$ since $w→0$ and $w\log R→θ>0$.
Also $B≠2$ eventually, so [modulus four is available](LocalRaceCost.lean).
If $N_x$ primes lie in the whole interval $[Y,Z)$, the [count in class three](LocalRaceCount.lean)
bounds the absolute excess of this consecutive subword by $2V$.
Within a periodic shell of period $P≤n$, each endpoint prefix of length
$k$ consists of $⌊k/P⌋$ copies and a remainder with absolute excess at
most $P$. A nonzero copy excess has magnitude at least one. Subtracting
the two prefix identities gives the [finite inequality](LocalPeriod.lean)
$$
 N_x≤P(1+2P+2V).
$$
Write $E=\exp((η/4)\sqrt{\log n})$. Small logarithmic error implies
$R≤n$, $E^4≤H≤n$ and $HV≤n$. Since $w≤N_x/n$ and $w\log R≥θ/2$,
[eventually $E N_x≥6n$](LocalRaceScale.lean). If $P<E$, the displayed
inequality gives $E N_x≤3E^3+2E^2V≤5n$, impossible.

### Specialization at a prime height

The [height theorem](HeightRace.lean) takes two [explicit inputs](HeightRaceTargets.lean#L20-L38).
Let $X=p_n$, $T=\exp(b\sqrt{\log X})$, $H=⌈T⌉$ and $R=⌈X^{1/4}⌉$.
For some fixed $b>0$ require the reduced-class error on $[X,2X)$,
summed through $R$ with the same exclusions as above, to be at most
$X/T^8$ for all sufficiently large $n$. This follows on paper from the
[wider-window estimate](#wider-windows) by taking $8b<c_3$.
The second input $2π(x)-π(2x)→∞$ gives the physical containment. This
is the exact [closed endpoint theorem on 4.33](external/DyadicPrimeDeficit.lean#L170-L180).
The 4.36 proof uses it as a premise. There is no cross-version kernel import.

First-order PNT at modulus one gives [the actual normalization](HeightRaceDensity.lean)
$w\log X→1$ on 4.36. The [rounding bounds](HeightRaceGrowth.lean)
give $X≤nT$ eventually together with the index asymptotic,
$R^2 T^{12}≤X$, $L≤T$, $1+2H≤T^2$. The [logarithmic error](HeightRaceCost.lean)
is then at most $2/T^3+1/T^5$. This supplies the criterion with $θ=1/4$,
sufficient for the denominator theorem. The sharper first- and second-moment
questions retain their own constants. A [different test with prime moduli](prime-modulus-race.md)
gives a stronger denominator bound on paper.

Run `bash research/check-marked-moments.sh` on the prepared Lean 4.36 pin.
Append `--denominator` to include the shell excursion and denominator transfer.
