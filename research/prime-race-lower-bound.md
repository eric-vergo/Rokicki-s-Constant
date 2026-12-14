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
