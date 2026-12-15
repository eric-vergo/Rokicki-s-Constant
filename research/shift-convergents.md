# A signed binary shift test for the original value

Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra).

For $1≤a≤D$ write $D=2^n q$ and $a=2^k u$ with $u,q$ odd. Set
$t=n-k$. The [residual identity](ShiftConvergent.lean#L12-L24) is

$$R=|Dρ-a|q/2^k=q^2|2^tρ-u/q|.$$

Fix $η>0$. The [reduction theorem](ShiftReduction.lean#L41-L71) proves
that arbitrarily large $D$ with $R≤D^{-η}$, allowing unreduced input,
are equivalent to arbitrarily large **reduced** $D$ with this bound
and $u/q$ an ordinary continued fraction convergent of $2^tρ$. Indeed
common scaling by $g$ multiplies $R$ by the square of the odd part of
$g$. Reduction can only improve the bound. Bounded reduced denominators
give finitely many strictly positive residuals by irrationality.
For reduced pairs $\min(n,k)=0$, $\gcd(u,q)=1$ and
$D=q2^{\max(t,0)}$. Both exponents are at most $⌊\log_2 D⌋$,
including the negative shift case since $2^k≤a≤D$.
[Legendre's criterion](ShiftConvergent.lean#L26-L40) forces the convergent
when $D^η>2$. The strict cutoff need only hold eventually.

The [native implication](external/ShiftConvergent.lean) proves that such
unbounded hits for one fixed $η>0$ imply transcendence of $ρ$.
**Unbounded occurrence is open.** The [split test](WideOrderTargets.lean#L20-L30)
with fixed $ε,η$ imposes *both* error $≤D^{-1-ε}$ and
$q/2^k≤D^{ε-η}$. Their product after multiplying by $D$ gives the
residual bound. A hit alone need not meet a prescribed split.
For example $5/7$ at $η=1/100$ qualifies since the 24-bit prefix
$11750764$ gives $0.700<ρ<0.701$ and $R<0.7<7^{-1/100}$. It fails the weight budget at $ε=1$.

## Checking finite heights

For any open bracket of $y=2^tρ$ with endpoints $A/b,C/d$,
$0<b<d$ and $|bC-Ad|=1$, the [three-candidate theorem](ShiftBand.lean#L51-L81)
covers all reduced fractions with $b≤q<d$ and $q^2|y-u/q|≤1$.
Test $A/b$ and $(C-jA)/(d-jb)$ for $j=1$ and $j=⌊(d-b)/b⌋$
when positive, filtering by the denominator interval.
Thus even when $D^η≤2$, no scan over a large partial quotient is needed.

The [CLI](check-shift-convergents.py) inverts an open interval from the
first prime digits. It checks the determinant and both endpoint bounds
for each bracket. If a quotient is ambiguous, its minimum can suffice
for a final bracket with $d$ above the cap. Otherwise the CLI reports
the uncovered denominators. For rational $η=m/l$ it bounds $R^l D^m$
by integer arithmetic. Unresolved comparisons appear under `undecided`.
Either kind of incomplete coverage gives `complete=false` and exit 1.
The finite implementation is tested separately from the Lean proofs.

```sh
python3 -I -B research/check-shift-convergents.py --height 18446744073709551616 --eta 1/4
python3 -I -B research/check-shift-convergents.py --height 18446744073709551616 --eta 1/100
python3 -I -B tests/test_shift_convergents.py -v
```

Both runs cover $1≤D≤2^{64}$ using 259 digits, all 129 shifts
from $-64$ through $64$, 2,573 brackets and 1,683 surviving candidates.

| $η$ | Negative shifts | Zero | Positive shifts | Total | Outside ordinary convergents of $2^tρ$ |
|---|---:|---:|---:|---:|---:|
| $1/4$ | 12 | 1 | 12 | 25 | 0 |
| $1/100$ | 436 | 11 | 483 | 930 | 108 |

At $η=1/4$ the largest hit is $67750501/96731136$ with $t=18$,
$q=369$ and $4301091433<10^{12}R<4301091434$.
At $η=1/100$ a convergents-only search misses both $23/32$ at
$t=5$ and $4096/5849$ at $t=-12$. The [controls](../tests/test_shift_convergents.py)
compare all reduced pairs through 256 for five exponents, check every
reported large-run hit and its convergent flag using 300 trial-division
digits, and exercise ambiguous prefixes and the exact Legendre boundary.

## How sparse must hits be?

For a finite set of primes $S$, let $U(n)$ be the product of the
prime-power parts of $n$ in $S$. The [exact identities](SmoothBridge.lean)
hold for any nonzero integer $a$, $D>0$ and real $x$ with

$$R_S=|Dx-a|D/(U(|a|)U(D)).$$

The two-coordinate [mixed test](MixedPowerTargets.lean) charges
$|x-a/D|$ times the two outside parts. This equals $(|a|/D)R_S$
even without reduction. For $1≤a≤D$, this factor is at most one,
so $R_S≤D^{-η}$ suffices for that mixed inequality. The same size
restriction bounds the numerator bins in the counting theorem.
For positive $a=Tu$, $D=Vq$ with $T=U(a)$ and $V=U(D)$, the residual is
$q^2|(V/T)x-u/q|$. Taking $S=\{2\}$ gives precisely the signed binary
test above.

The [finite bound](SmoothPacking.lean) divides $B^M≤D<B^{M+1}$ into
at most $(2M+1)^{|S|}$ classes for any real $B>1$ and integer $M≥0$.
Each prime contributes the bin $i$ when its power in the numerator
lies in $[B^i,B^{i+1})$, or $-i$ for the denominator. Reduction means
at most one side has a nontrivial power. Powers below $B$, including
one, give zero on either side. With no primes there is just one class.

For two pairs $(a,D),(c,E)$ in one class put
$G=\gcd(a,c)\gcd(D,E)$. The [prime-by-prime estimate](SmoothBins.lean)
gives $U(a)U(D)≤B^{|S|}G$ and the analogous bound for $c,E$.
If both residuals are at most $1/(2B^{|S|+1})$, then
$|Dx-a|E<G/2$ since $E/D<B$. Similarly $|Ex-c|D<G/2$.
The determinant $aE-cD$ is a multiple of $G$ of magnitude below $G$.
The reduced pairs therefore coincide.

For each $η>0$ choose an integer $M$ with $Mη>|S|+2$ and use
$B_i=\exp(((M+1)/M)^i)$. Each interval ends where the next begins.
In it $2B_i^{|S|+1}≤D^η$. Only $O_{S,η}(1+\log\log X)$ intervals can
start below $X$, and only finitely many pairs lie below
the first. The [uniform result](SmoothCount.lean) bounds the total by
$C(S,η)\log\log X$ for $X≥3$.

This growth rate is attained by a [model irrational](SmoothModel.lean).
For any integer $m≥η+3$ put ones at positions $m^j$ for $j≥0$ and
zeros elsewhere. Each truncation through $m^j$ has odd numerator,
denominator $D=2^{m^j}$ and tail at most $2/D^m$. Thus
$R_S≤2D^{2-m}≤D^{-η}$ even for empty $S$. At $X=2^{m^n}$ there are
at least $n+1$ hits, and $\log\log X=n\log m+\log\log 2$.
This establishes sharpness for a bound uniform in the real input.

For [the actual prime reading](SmoothExample.lean), the digits from
$3,5,7$ give $5/8≤ρ≤6/8$. At $8/9$ the joint $S=\{2,3\}$ residual is
$(8-9ρ)/8≤19/64<9^{-1/2}$. Dropping either prime gives a residual
above one. This distinguishes finite witnesses. The occurrence of
infinitely many qualifying hits for $ρ$ remains open.

## How large are the exceptional sets?

Fix a finite prime set $S$ and $η>0$. For $1≤a≤D$, even without reduction,
the sets of reals $x$ with arbitrarily large qualifying $D$ satisfy these
[Hausdorff dimension bounds](SmoothMetric.lean).

| Test | Dimension at most |
|---|---|
| $R_S≤D^{-η}$ | $2/(2+η)$ |
| $|x-a/D|≤D^{-2}$ and $U(a)U(D)≥D^η$ | $\max(0,1-η/2)$ |

Both sets have Lebesgue measure zero. This leaves membership of $ρ$ open.
At $S=\{2\}$ the second test includes ordinary convergent hits.
For a dimension parameter $s$ above the respective bound,
$|x-a/D|^s≤f(a)f(D)$ with $f(n)=U(n)^κ/n^r$. Use $(κ,r)=(s,s(1+η/2))$
or $(1,s+η/2)$ respectively. Since $r>\max(κ,1)$, the
[series](SmoothMetricSeries.lean) converges by removing the selected
prime powers one by one. The resulting [interval cover](SmoothMetricCover.lean)
has finite cost.

With the project dependencies built on Lean 4.36, run

```sh
(
  set -eu
  out=$(mktemp -d "$PWD/.lake/metric.XXXXXX")
  trap 'rm -r -- "$out"' EXIT
  mkdir "$out/research"
  export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)" LEAN_NUM_THREADS=1
  for m in MixedPowerTargets SmoothPackingTargets SmoothMetricTargets \
      SmoothMetricSeries SmoothMetricCover SmoothMetric; do
    lean -j1 -DautoImplicit=false -R "$PWD" -o "$out/research/$m.olean" "research/$m.lean"
    case "$m" in SmoothMetric*) "$(lean --print-prefix)/bin/leanchecker" -v "research.$m";; esac
  done
)
```

## Binary digits of shifted approximants

For each $ε>0$ there is $c>0$ such that for every fixed $A≥0$,
eventually for all $1≤d≤(\log n)^A$, each binary symbol occurs at least
$cn/d^{1+ε}$ times at zero-based fractional positions $[n,2n)$ of every
$y$ within $2^{-4n}$ of $(2^d+1)ρ$. This includes
[$y=(2^d+1)u/D$](external/PrimeLagCarry.lean) for every integer $u$ with
$|ρ-u/D|≤1/D^2$ and $2^{4n}(2^d+1)≤D^2$. Use terminating digits at dyadics.

The [finite rule](PrimeLagCarryCount.lean) loses at most one from each
equal-pair count. With the stated precision the [prefix carry](PrimeLagCarryState.lean)
lies between $-1$ and $2$. Either extreme would propagate forward until
a later opposite digit. Both digits occur in $[2n,4n)$ by the lag-one
bound. The remaining carries telescope. For a hand check take $n=4$,
$d=1$ and $u/D=699/998$. The [24-bit interval](CrossBaseBias.lean)
gives the error bound. The prime block 0011 has one pair of each kind,
and $2097/998$ has block 1001. The test concerns ordinary bits. Signed representations may have
fewer terms.

## Distance from short rational templates

Fix $ε>0$. Each lower bound below has its own $c_ε>0$. For every fixed
$A≥0$ the bounds hold eventually in $n$, simultaneously for all
$1≤P≤(\log n)^A$. Use zero-based fractional digits and terminating
expansions at dyadics.

1. Every binary word periodic from index $n$ with period $P$ differs
   from the prime digits in at least $c_ε n/P^{1+ε}$ places on $[n,2n)$.
   This includes $r=u/(2^t q)$ for all integers $u$, $0≤t≤n$ and
   $q>0$ dividing $2^P-1$. No reduction or balance assumption is needed.
2. Now require $q∤|u|$. Suppose
   $|ρ-r-\sum_{v∈S}σ_v2^{-v}|≤2^{-(2n+P+1)}$ for a finite set $S$ of
   nonnegative integers and $σ_v=±1$. Then at least $c_ε n/P^{2+ε}$
   exponents belong to $(n,2n+P+1]$.
3. Under the same nonconstant grid condition, with no approximation
   hypothesis, the binary digits of $ρ-r$ change between $j$ and $j+1$
   for at least $c_ε n/P^{2+ε}$ indices $j∈[n,2n+P)$. In particular,
   for each fixed non-dyadic rational $r$, some $c_r>0$ gives at least
   $c_r N$ changes wholly within the first $N$ places eventually.
   [The fixed theorem](PrimeTemplateFixed.lean) includes $ρ-1/3$.
   The existence of a limiting frequency and normality remain open.

For the [first assertion](external/PrimeTemplate.lean), any model period
has sign mean $m$ and centered discrepancy at most $4P$ on every
subinterval. Give each wrong place weight two. The [weighted window
test](PrimeTemplateWindow.lean) with lag parameter $4P$ charges these
weights and $|m|$ to the prime windows. [Modulus-four balance](PrimeTemplateMean.lean)
controls the total cost $n|m|$ using the same errors, $4P$ and the
prime progression error. The [even moment](PrimeTemplateBudget.lean)
can have any fixed order, giving the stated loss.

A [mismatch at i](PrimeTemplateMatch.lean) forces a signed exponent
in $(i,i+P+2]$ in the second assertion or a change in $[i,i+P+1)$
in the third. Otherwise the scaled correction lies within $2^{-P-2}$
of an integer. The nonconstant grid keeps $2^i r$ at distance
at least $1/q>2^{-P}$ from every integer. Each exponent is charged
at most $P+2$ times and each change at most $P+1$ times.

**Hand check.** Take $n=4$, $r=1/3$, $P=2$. On $[4,8)$ the blocks
0011 and 0101 differ twice. The [24-bit enclosure](CrossBaseBias.lean)
puts $ρ-1/3$ in the eleven-bit cell 01011101111. The changes in
$[4,10)$ start at 5 and 6. The signed correction
$2^{-1}-2^{-3}-2^{-7}=47/128$ has error at most
$1519/12582912<2^{-11}$. Only exponent 7 lies in $(4,11]$.
These check the finite charges, without using an asymptotic threshold.

## Shifted block numerators

Fix a non-dyadic rational $x=u/b$, $b=2^tq$ with $q>0$ odd and
$q∤|u|$. For all large $L$, every $r≥0$ and $D=2^r(2^L-1)$, take any
integers $a,k$ with $|ρ-a/D|,|x-k/D|≤1/D$. In every finite expression
$a-k=\sum_{j∈S}σ_j2^j$ with distinct nonnegative exponents and signs
$±1$, at least $c_xL$ terms have
$r+⌊L/4⌋≤j<r+⌊3L/4⌋$, for some $c_x>0$. The
[prime application](external/PrimeNumerator.lean) includes the ordinary
ones of $|⌊Dρ⌋-⌊Dx⌋|$. For $b∣D$ take $k=u(D/b)$, in particular for
any $a/D$ with error at most $D^{-2}$. Reduction is unnecessary.

The [proof](PrimeNumerator.lean) bounds the error of
$x+(a-k)/2^{r+L}$ by $(2+|ρ-x|)2^{-L}$. Fold the terms above position
$r+L$ into an integer added to $x$, preserving $q∤|u|$. Reverse the
remaining exponents by $v=r+L-j$ and apply the signed bound at
$n=⌊L/3⌋$. Infinitely many quadratic-quality approximations of this
form remain unproved.

**Finite checks.** The [24-bit enclosure](CrossBaseBias.lean) gives
$|ρ-353/504|≤3539/1056964608<1/504^2$. Here $r=3,L=6$, and
$353-504/3=185$ has ones at positions 4 and 5 in $[4,7)$.
The eventual qualifier matters. For $r=0,L=12$ the same enclosure gives
$⌊4095ρ⌋-4095/5=2868-819=2049$, with no ones in $[3,9)$.

## Denominators near powers of two

Let $J≥L$, $D>0$, $|D-2^J|≤2^{J-L}$ and $n=⌊L/3⌋$.
Take any integer $a$ with $|ρ-a/D|≤1/D$, including $⌊Dρ⌋$.
The [prime application](external/PrimeNearPower.lean) applies to $B=a$
and to $B=a-k$ for $|x|≤1$, $x=u/2^t$, $t≤n$, $|x-k/D|≤1/D$.
For all sufficiently large $L$, uniformly in these parameters,
the bits of $|B|$ at exponents $J-1-i$ for $n≤i<2n$ equal the
prime digits at $i$, complemented when $B<0$. If $w$ counts these
ones then $|2w-n|≤Cn\exp(-c\sqrt{\log n})$. Thus the fraction of
ones tends to $1/2$. Every expansion of $B$ in distinct signed powers
of two needs at least $\exp(d\sqrt{\log n})/2$ terms in
$[J-2n,J-n)$, for positive constants $C,c,d$.

The error of $x+B/2^J$ is at most $4/2^L$. A
[later change](PrimeNearPowerWindow.lean) at $2n≤j≤L-5$ keeps the
scaled value at least $1/4$ away from each integer, protecting the
[earlier floors](PrimeNearPowerRecover.lean) against a rounding carry.
Each [signed term](PrimeNearPowerCharge.lean) can then cover at most
two changes in the recovered interval.

**Binary factors.** If $2^{J-m}∣a$ with $0≤m≤L$, the
[trailing bound](PrimeNearPowerTrailing.lean) gives
$L-m≤5+CL\exp(-c\sqrt{\log L})$. If $D≠2^J$, its binary factor
divides $D-2^J$ and is at most $2^{J-L}$. Quadratic accuracy excludes
$D=2^J$ eventually by the same constant-run argument at precision $2J$.
For every fixed $ε>0$, eventually in $J$ with
$J-L≤\min(1/2,ε/8)J$, every $|ρ-a/D|≤1/D^2$ therefore forces
$a≠0$ and $2^{v_2(|a|D)}<D^ε$, with no reduction hypothesis.
The [product and sequence theorems](PrimeNearPowerProduct.lean) include
all $J_i→∞$ with $(J_i-L_i)/J_i→0$. This excludes the large binary
factor test there. The existence of hits elsewhere remains open.

**Checks.** With $L=J=12$ take $D=4097$. The
[24-bit enclosure](CrossBaseBias.lean) gives $a=⌊Dρ⌋=2869$ and
$k=⌊3D/4⌋=3072$. Exponents 7 down to 4 give 0011 for $a$ and 1100
for $|a-k|=203$. It also gives $|ρ-180/257|≤47725/4311744512<1/257^2$,
an actual finite quadratic hit with binary factor four.

The signed bound fails for unrestricted $D$ at precision $1/D$ and $x=0$. Take $a=2^J$
and $D=⌊a/ρ⌋$, giving $|Dρ-a|<ρ<1$ with only one term.
The [arbitrary-denominator order test](WideOrderTargets.lean)
requires error at most $D^{-1-ε}$.

## A multiple near a power of two

Fix $ε>0$ and $δ=\min(1/16,ε/32)$. For all sufficiently large $J$,
let $b,D$ be positive integers with $b≤D^{1+δ}$ and
$|bD-2^J|≤2^{δJ}$. For every integer $a$ with $|ρ-a/D|≤1/D^2$,
the [multiplier theorem](PrimeMultipleValuation.lean) gives
$bD≠2^J$, $a≠0$ and $2^{v_2(|a|D)}<D^ε$. There are no coprimality
requirements. In particular one may take $b≤D$.

The [height estimate](PrimeMultipleHeight.lean) gives $2^{J-1}≤D^3$
and bounds both $|bD-2^J|$ and $b/D$ by $2^R$ for $R≤2δJ$.
Hence $|2^Jρ-ba|≤2^{R+1}$. A binary factor of $a$ cancels in
$ba/2^J$ even if $b$ is even. The dyadic clearance bound gives
$v_2(|a|)<3δJ$. Exact equality $bD=2^J$ would make $D$ a large
power of two. Otherwise $v_2(D)≤R$ by divisibility of the residual.

This [includes both signs](PrimeMultipleDivisor.lean) when $D$ divides
$2^J±1$ and is at least its cofactor. For even $J≥4$ take
$D=(2^J-1)/3$, so $5·2^J/16≤D≤3·2^J/8$. Its doubling order is exactly
$J$, already large enough for the [order test](WideOrderTargets.lean).
For example $J=10$ gives $D=341$. Infinitely many quadratic approximants
in this family remain unproved. The proof gives no such bound on the
binary part of the product for denominators with no qualifying multiple.
Infinitely many hits outside the excluded families remain open.

**Finite controls.** The quadratic hit $180/257$ above has
$255·257=2^{16}-1$. Its binary factor $4$ exceeds $257^{1/5}$,
so one cannot remove the large-$J$ condition. The same enclosure gives
$|ρ-21/30|≤33569/83886080<1/30^2$ with $17·30=2^9-2$. This
unreduced hit checks the error calculation only, since the residual
$2$ exceeds $2^{9δ}$ for every allowed $δ$.
Also $|ρ-3/4|≤208037/4194304<1/4^2$
with $4·4=2^4$, so eventuality matters even for exact powers.

## Moving coefficients of small order

Fix $0<α<1/6$ and $ε>0$, with $δ=\min(1/16,ε/32)$ as above.
For all sufficiently large $J$, take any positive integers $A,P,b,D$
with $A∣2^P-1$, $P≤J^α$, $b≤D·2^{δJ}$ and $|bD-A2^J|≤2^{δJ}$.
The [moving coefficient theorem](external/PrimeMovingGrid.lean) gives
$bD≠A2^J$, $a≠0$ and $2^{v_2(|a|D)}<D^ε$ for every integer $a$
with $|ρ-a/D|≤1/D^2$, even for unreduced fractions.

Put $S=⌊δJ⌋+1$. Eventually $10S<J$, $A≤2^S$ and the
[prime grid bound](PrimeMovingGridScale.lean) puts $A2^nρ$ at distance
at least $2^{-S}$ from every integer for $J/2≤n≤J$.
Since $|A2^Jρ-ba|≤2^{S+1}$, the [earlier grid](PrimeMovingGridFinite.lean)
at $J-4S$ rules out $2^{4S}∣ba$. If $bD=A2^J$, then $D≥2^{J-4S}$,
but the grid at $J$ gives $2^{-S}≤b/D$, hence $D^2≤2^{J+2S}$,
a contradiction. The nonzero residual gives $v_2(D)≤S$.
The product valuation is thus below $5S$, sufficient since $D^2≥2^{J-1-S}$.

**New denominators.** For $D=3·2^J-1$ use $A=3,P=2,b=1,α=1/7$.
The period cutoff holds from $J=128$. In contrast, for $J≥8$
the [arithmetic separation](PrimeMovingGridSeparation.lean) gives
$|bD-2^k|>2^{k/16}$ for every $0<b≤D^{1+1/16}$ and every $k≥0$.
For $k≥3J$ use $bD≤2^{k-1}$. For $k=hJ+r<3J$ with $0≤r<J$,
$3^h(bD-2^k)+2^r$ is a nonzero multiple of $D$, giving
$D≤18|bD-2^k|$ for every positive $b$. Thus every positive doubling
period of $D$ is at least $3J$. At $J=8$ the order of $767$ is $348$,
and over all positive $b$ and $0≤k<24$ the minimum residual is $71$
at $b=10937,k=23$. This checks separation only. Infinitely many
quadratic hits in this family remain unproved.
