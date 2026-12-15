# The peak at the positive real edge of the disk

Authors: Eric Vergo and OpenAI Codex (GPT-6.3 Astra).

Write δ = 1−r and measure the angle θ from the positive real axis. On the angular scale θ = tδ, the peak in the surface of F has the limiting complex profile

    δ F(r exp(itδ)) → 1/(2(1−it)).

The convergence is uniform for t in each bounded interval. At the center the surface height grows like −log(2δ). At fixed t the height relative to the center tends to −log(1+t²)/2 and the phase tends to arctan(t). The [Lean statements](DigitProfileTargets.lean) use the [actual series](../RokickiConstant/General/GeneratingSeries.lean#L16-L25), starting with the coefficient of $z$ for the prime 3. In particular $F(1/2)=ρ$. The [unconditional proof](DigitBoundary.lean) of the uniform complex profile and the energy fractions uses the [prime digit density](../RokickiConstantPNT/DigitDensity.lean#L75). The logarithmic height and phase descriptions are interpretations of this profile. [Verification scope](verified-program.md#angular-profile) · [Phase-colored surface](figures/digit-series-surface.png)

## Proof of the profile

Let Aₙ = ∑ⱼ₌₁ⁿ(dⱼ−1/2), so Aₙ/n → 0. Summation by parts inside the disk gives

    F(z) = z/(2(1−z)) + (1−z) ∑ₙ₌₁^∞ Aₙ zⁿ.

For any ε > 0 there is M such that |Aₙ| ≤ εn for all n ≥ M. The terms with n < M contribute a bounded amount to the sum. The remaining absolute sum is at most εr/(1−r)². Consequently δ²∑|Aₙ|rⁿ → 0. When |t| ≤ T, z = r exp(itδ) satisfies |1−z| ≤ (1+T)δ. The contribution of the centered series to δF(z) tends uniformly to zero. The [formal Abel estimate](DigitAbel.lean) bounds $|A_n|$ by $εn+B$ at all indices. The [angular limit](DigitProfile.lean#L21-L86) uses the continuous extension of $(\exp w-1)/w$ to $w=0$. This gives $(1-z)/δ → 1-it$ jointly as $r→1^-$ and the angular parameter approaches $t$. Compactness gives uniformity on bounded intervals. The claimed profile follows since |1−it| ≥ 1.

## Where the maximum can be approached

For $r_j→1^-$ and any sequence $|z_j|=1$, the [prime series satisfies](external/DigitPeak.lean#L14-L21)

$$
(1-r_j)|F(r_j z_j)|→1/2
\quad\Longleftrightarrow\quad
|1-z_j|/(1-r_j)→0.
$$

Indeed, $|F(rz)|≤F(r)$ by nonnegative digits, so the earlier radial profile gives
the asymptotic maximum. The [uniform gap](DigitPeakTargets.lean) holds outside
**every** fixed chordal neighborhood $|1-z|<a(1-r)$, $a>0$. For all $r$
sufficiently close to one, the normalized amplitude outside is at most
$1/2-c_a$ for some $c_a>0$. This controls height. It does not determine the
remaining angular energy or rule out smaller peaks.

Write $G(w)=w/(1-w)-2F(w)$, with coefficients $±1$. To prove a uniform gap
below one for $(1-r)|G(rz)|$, first [align the phase](DigitPeakPhase.lean)
of the sum. For each rotated signed unit term $v$, use
$4\Re v≤3+\Re(v^2)$, since the difference is $2(1-\Re v)^2$.
Squaring removes the sign. Summing with weights $r^{n+1}$ gives

$$
4|G(rz)|≤3r/(1-r)+r/|1-rz^2|.
$$

If $|1-rz^2|≥2(1-r)$, this bounds the normalized amplitude by $7/8$.
Otherwise $|1-rz|\,|1+rz|≤3(1-r)$, so at least one factor is at most
$3(1-r)$. Near $+1$ the [local Abel estimate](DigitPeakLocal.lean)
gives $(1-r)|G(rz)|→0$ uniformly. Near $-1$ use [adjacent ones](DigitPeakAdjacent.lean).
The coefficients of $(1-w)G(w)$ after the first are differences of
consecutive signs, of magnitude at most two and zero on each 11 pair.
Such a pair starting at index $n$ saves $2r^{n+2}≥2r^{2n+3}$, so

$$
|1-rz|\,|G(rz)|≤r+2r^2/(1-r)-2E_1(r).
$$

The [prime lag bound](external/DigitModeLower.lean) supplies
$(1-r^2)E_1(r)≥c>0$ eventually. Since $|1-rz|≥2-3(1-r)$ in this case,
the [signed gap](DigitPeakSigned.lean) follows. For $F$, use this gap
where $|1-rz|/(1-r)$ is large. Where this ratio is bounded, combine the
local estimate with [the chord identity](DigitPeakRaw.lean)
$|1-rz|^2=(1-r)^2+r|1-z|^2$. This gives the uniform raw gap and the
[sequence equivalence](DigitPeakSequence.lean).

Density alone would fail. The alternating control 1010… gives $F(w)=w/(1-w^2)$,
so $(1-r)|F(-r)|=r/(1+r)→1/2$ and $E_1(r)=0$. Its signed series
$G(w)=-w/(1+w)$ also attains normalized amplitude tending to one at $-r$.

## Fraction of angular mean-square magnitude

For fixed T ≥ 0 the shrinking arc |θ| ≤ Tδ contains a limiting fraction arctan(T)/π of the total integrated squared magnitude. In particular the arc with T = 1 captures one quarter. Taking T → ∞ **after** the radial limit gives one half. Identifying the distribution of the other half on larger angular scales requires more information about the prime digits.

Indeed, integrating the absolutely convergent double series around the circle kills unequal exponents. The angular mean of |F|² is ∑dₙ² r^(2n) = F(r²). Applying the radial result at r² gives δF(r²) → 1/4. For the integral over the arc, change variables to t = θ/δ and use the uniform profile. The integral over the arc multiplied by δ tends to the integral of 1/(4(1+t²)) over [−T,T]. The integral over the full circle multiplied by δ tends to π/2. Their ratio is the stated limit.

Lean proves [orthogonality for finite polynomials](DigitOrthogonal.lean), then passes to the full [integral by dominated convergence](DigitParseval.lean#L32-L85). These are integrals in radians, without a factor of $1/(2π)$. For the [shrinking arc](DigitArc.lean#L38-L82), the limit after multiplying by $δ$ is $\arctan(T)/2$. At $T=1$ this gives $(π/8)/(π/2)=1/4$. The iterated limit $1/2$ is an immediate further deduction. Neither a diagonal limit for growing $T$ nor a full angular weak limit follows from the fixed-$T$ formula alone.

For a finite check, the odd primes $3,5,7,11$ give $z+z^3+z^4$. At $r=1/2$ the polynomial equals $11/16$ on the positive axis. Its mean square on the full circle is $1/4+1/64+1/256=69/256$, giving unnormalized integral $2π·69/256$.

## Numerical check at T = 1

| Radius r | Prime digits used | (1−r)F(r) | Fraction of squared magnitude in the arc |
|---|---:|---:|---:|
| 0.9 | 241 | 0.508173 | 0.260029 |
| 0.99 | 2750 | 0.514098 | 0.254925 |
| 0.999 | 29919 | 0.504948 | 0.251532 |
| 0.9999 | 322346 | 0.501470 | 0.250444 |

To reproduce the table, take N = ceil(log(δ·10⁻¹⁰)/log r) odd-prime digits and evaluate the resulting polynomial by Horner's rule. The absolute tail of F is at most r^(N+1)/δ. For the angular numerator use composite Simpson quadrature with 64 equal panels on t in [0,1], multiply by 2δ to account for the angle scale and conjugation, and divide by 2πF(r²). Halving the panel count changes the displayed fractions by less than 3·10⁻¹⁰. This is a numerical comparison of two meshes. The limiting fractions follow from the integral argument above.

An independent calculation generated the coefficients with a segmented sieve. It summed the squared values over equally spaced points on the *whole* circle using an FFT of length greater than the polynomial degree. Discrete orthogonality makes that mean exact for the truncated polynomial up to floating-point error. On the small arc it used 24-point Gauss–Legendre quadrature and summed complex exponentials directly. Both calculations gave 0.260028955, 0.254925450, 0.251532129 and 0.250444429 at the four radii.

## Angular modes and prime pairs

For any half-width $w(r)$ with $w(r)/(1-r)→∞$, the [lower limit](DigitWideArc.lean)
of the arc share is at least $1/2$. For each fixed $T$, the wider arc
eventually contains the arc of half-width $T(1-r)$. Its energy is at least
as large by nonnegativity. This includes shrinking widths such as $√{1-r}$.
Equality remains open. For geometric arcs take $w(r)≤π$ eventually, as the
formal integral counts repeated turns for larger widths.

Write $b_i$ for the digit of the odd prime of index $i$ starting at $i=0$
for 3. With $0≤r<1$ and integer $d≥0$, the [exact coefficient](DigitFourier.lean)
is real and nonnegative:

$$
E_d(r)=\frac{1}{2π}\int_{-π}^π e^{-idθ}|F(re^{iθ})|^2\,dθ
      = r^{d+2}\sum_{i≥0} b_i b_{i+d}r^{2i}.
$$

Thus $E_0$ is the angular mean square, and $E_d/E_0$ is the coefficient
after normalizing to total mass one for $r>0$. In the four-digit polynomial
above the positive coefficients at $r=1/2$ are $E_1=1/128$, $E_2=1/16$,
$E_3=1/32$, then zero. For example only the powers 3 and 4 contribute at lag one.

For every $ε>0$ there is a $c_ε>0$ such that for **every fixed** $A≥0$,
as soon as $r<1$ is sufficiently close to 1 depending on $ε,A$, both
$(1-r^2)E_d$ and $E_d/E_0$ are at least $c_ε/d^{1+ε}$
simultaneously for $1≤d≤(\log(1/(1-r)))^A$.
The [prime input](external/PrimeLagNearLinear.lean) counts equal pairs
of ones in the shell $n≤i<2n-d$, with $n=⌈1/(1-r)⌉$.
Their exponents $i+(i+d)+2$ are at most $4n$. For $r≥1/2$,
$\log r≥1-1/r≥-2(1-r)$, so $r^{4n}≥\exp(-16)$.
The [transfer](DigitModeLower.lean) uses $n(1-r^2)≥1$ and
$0<E_0≤1/(1-r^2)$. [Lean application](external/DigitModeLower.lean).

## Pair limits and the angular probability law

For each $d≥0$ and $0≤L≤1$, the [radial equivalence](DigitPairLimit.lean#L47)
is

$$
(1-r^2) E_d(r)→L \quad\Longleftrightarrow\quad
\frac{1}{N}\sum_{i=0}^{N-1} b_i b_{i+d}→L.
$$

The left limit uses $r→1^-$ and the right uses $N→∞$ with $d$ guard
digits. The $d=0$ case has $L=1/2$ from prime digit density.
For the [converse](DigitTauber.lean), center the coefficients by $L$.
Polynomial tests of $s^i$ preserve vanishing Abel averages by using the
limits along $s,s^2,s^3,…$. Uniform approximation extends this to
continuous tests on $[0,1]$. With $s=\exp(-1/N)$ the [cutoff](DigitTauberCutoff.lean)
keeps weights exactly one through $(1-δ)N$, tapers continuously and
vanishes at and after $N$. The error in the sum is at most $δN$,
and $N(1-s)≥1/2$ for $N≥1$. Let $δ$ tend to zero after $N$.

The [weak-limit theorem](DigitWeak.lean#L72) proves the following
**equivalence**. For every continuous complex test $f$ on the circle,

$$
\frac{\int_{-π}^π f(θ)|F(re^{iθ})|^2\,dθ}{\int_{-π}^π |F(re^{iθ})|^2\,dθ}
\longrightarrow \frac{f(0)}2+\frac{1}{4π}\int_{-π}^π f(θ)\,dθ
$$

if and only if the pair averages above tend to $1/4$ at every fixed
positive lag. The [character computation](DigitWeakCharacter.lean)
divides $E_d$ by $E_0$. Its limit for a nonconstant character must be
$1/2$. [Density of trigonometric polynomials](DigitWeakDensity.lean)
suffices because both normalized averages have norm at most one.
The transfer uses the actual prime density on Lean 4.36 and requires
no prime-pair estimate. Whether the equivalent conditions hold remains
open.

## A nonnormal stream with all pair frequencies uniform

[Lean proves existence](DigitPairCounter.lean#L35) of a binary stream
which fails [normality](GapWordNormality.lean#L93) but has frequency
$1/4$ for each pair of symbols at every fixed positive lag.
A [fair source](PrimeXorBlockSource.lean#L105) supplies independent
aligned blocks in the sense of limiting frequencies. Adjacent XOR
within each cycle of four outputs a [nonnormal stream](PrimeXorParityLimit.lean#L53)
with vanishing sign products for every set of offsets of size one
or two. For $σ(0)=1$ and $σ(1)=-1$ the pair indicator is
$(1+σ(a)σ(x_i))(1+σ(b)σ(x_{i+d}))/4$. Only the constant term survives.

For a separate hand check, encode successive uniform four-letter symbols by
$000,011,101,110$. If every fixed block of symbols has its uniform
frequency, every pair of distinct bit positions has uniform joint
frequencies, both within a triple and across triples. The frequency
of $111$ is $(0+1/8+1/8)/3=1/12$, below $1/8$. One such symbol
sequence concatenates, at stage $m≥1$, $m$ copies of the listing of all
length-$m$ words. For fixed block length $k≤m$, the internal offsets of
each complete listing are uniform. Boundary offsets have proportion
at most $(k-1)/m$, and a partial listing contributes at most $m4^m$
symbols against at least $(m-1)^2 4^{m-1}$ preceding symbols for $m>1$.
Both errors vanish. This control is a mathematical example outside
the Lean theorem.

## Higher products to test

For any real coefficients $|a_n|≤1$, write $H(z)=\sum_{n≥0}a_n z^{n+1}$.
Take a set $J$ of $k≥2$ distinct nonnegative offsets including zero, and
enumerate the other offsets as $u_1,…,u_{k-1}$. The [Lean definition](DigitTurnTargets.lean)
uses the list of the finite set with zero erased. Integrate

$$
(1-r^k)\prod_{j=1}^{k-1}\left(e^{-iu_jθ_j} H(re^{iθ_j})\right)\,
\overline{H(re^{i\sum_jθ_j})}
$$

over the $k-1$ angles, each with $dθ/(2π)$ on $[-π,π]$. The
[checked coefficient](DigitTurn.lean) equals

$$
(1-r^k)r^{k+\sum_{u∈J}u}\sum_{n≥0}(r^k)^n\prod_{u∈J}a_{n+u}.
$$

The [successive integrations](DigitTurnExpansion.lean) select exponent
$n+u_j+1$ from each ordinary factor against exponent $n+1$ of the
conjugate. The result is independent of the enumeration.
For $|\prod_{u∈J}a_{n+u}-L|≤1$ at every start, the [limit is $L$ iff
the ordinary product mean tends to $L$](DigitTurnLimit.lean), using
$s=r^k$ and the bounded Tauberian theorem. In particular it is a
coefficientwise limit. No bound on total variation or convergence for
all continuous tests is assumed for these higher products.

For the actual digits use $G(z)=z/(1-z)-2F(z)$, with coefficients
$1-2b_n$. For any fixed set of orders $S$ containing a positive
multiple of each positive integer, including for instance the factorials,
[normality of $ρ$](DigitPrimeSigned.lean) is equivalent to the coefficients
above for $G$ tending to zero at every such $J$ with $k∈S$.
The single-position order is unnecessary since testing divisibility
by $2d$ still supplies a multiple of each $d≥1$ with order at least two.
The [universal classification](DigitSigned.lean) follows from
[translation of the least offset](DigitTurnShift.lean) and the
[sparse sign criterion](SparseWalsh.lean#L106). For a characterization
valid on **every binary stream**, the multiple condition is also necessary
by the [parity counterexample](PrimeXorParityLimit.lean#L53-L72).
This gives no necessity claim on $S$ for an individual stream.
The required limits at the prime digits are open.

### Uncentered products at sparse orders

For the original $F$, [normality of $ρ$](DigitPrimeRaw.lean) is equivalent
to the same coefficients tending to $2^{-k}$ for every such $J$ with
$k∈S$, $k≥2$, for **any unbounded set** $S$. The [powers of two](DigitRawWeak.lean)
already work. They miss multiples of three, so they fail as a universal
signed test. For raw products, [unboundedness is necessary](DigitRaw.lean)
when the test must work for every binary stream. A parity construction
with block size above all tested orders has every tested moment correct
and fails normality. Neither universal necessity result restricts which
sets might suffice for the single stream of $ρ$.

Here is the key [descent](DigitMomentDescent.lean). Let $0≤a_n≤2$ and
suppose that every product at distinct offsets of order $m$ or $l$
has limiting mean one, $1≤m<l$. For binary input take $a_n=2b_n$.
Fix $j≤l$ offsets, write $A_n$ for their product, and choose $R$ beyond
them. Let $x_n$ be the average of $a_{n+R},…,a_{n+R+M-1}$. The averages
over $0≤n<N$ of $x_n^m$, $x_n^l$ and $A_n x_n^{l-j}$ approach one
[first in $N$, then in $M$](DigitMomentMixed.lean). Indeed, each expansion
of a power $h$ samples $h$ positions with replacement. The fraction with
repetitions is $1-M^{\underline h}/M^h$, where the numerator of the ratio
is the falling factorial. It tends to zero and all products are bounded
by $2^l$. Thus for every tolerance, all large $M$ work for all sufficiently
large $N$ depending on $M$, without requiring convergence of repeated terms.

The [scalar inequality](DigitMomentScalar.lean) for every $x≥0$,

$$
(x-1)^2≤m(x^l-1)-l(x^m-1),
$$

forces the mean square deviation of $x_n$ from one to vanish in this
order of limits. [Cauchy–Schwarz](DigitMomentVariance.lean) now permits
removing $x_n^{l-j}$, since $|x^h-1|≤2^h|x-1|$ on $[0,2]$. The mean
of $A_n$ is independent of $M$, giving the usual limit as $N$ grows.
[Expanding the products](DigitRawBridge.lean) recovers all signed biases.
For $ρ$ the prime number theorem already supplies order one. Thus limits
for **all sets of $l$ distinct offsets containing zero** at just one
fixed $l≥2$ imply every positive order up to $l$, including the
[pair criterion for weak angular convergence](DigitRawWeak.lean).
The required higher-order limits remain open.

As a finite check, truncate both series after the four bits 1011. At
$r=1/2$ and offsets $0,2,3$, only the first start contributes, giving
$(1-1/8)2^{-8}=7/2048$ for $F$ and its negative for $G$. At offsets
$0,1,2$, the two raw products vanish and both sign products are positive,
giving zero for $F$ and $(1-1/8)2^{-6}(1+1/8)=63/4096$ for $G$.
