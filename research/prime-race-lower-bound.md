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
The alternating sum, its contribution to the model, the comparison by
squared distance and the limiting implication are formalized. The
construction just given and the analytic estimates are mathematical
arguments outside Lean.

For an exact check take $X=13$ inclusive, $H=5$, $R=3$, $N=5$.
Then $L(n)=7/2-2\mathbf1_{2∣n}-(3/2)\mathbf1_{3∣n}$. Directly
$E=11$, $W(C_P)=19$, $W(C_L)=579/4$, and $W(S_R)=11/2$.
The energy ratio is $11/25$, illustrating the distinction between a
lower limit and a bound at every sample size.
