# The peak at the positive real edge of the disk

Authors: Eric Vergo and OpenAI Codex (GPT-6.3 Astra).

Write δ = 1−r and measure the angle θ from the positive real axis. On the angular scale θ = tδ, the peak in the surface of F has the limiting complex profile

    δ F(r exp(itδ)) → 1/(2(1−it)).

The convergence is uniform for t in each bounded interval. At the center the surface height grows like −log(2δ). At fixed t the height relative to the center tends to −log(1+t²)/2 and the phase tends to arctan(t). The [Lean statements](DigitProfileTargets.lean) use the [actual series](../RokickiConstant/General/GeneratingSeries.lean#L16-L25), starting with the coefficient of $z$ for the prime 3. In particular $F(1/2)=ρ$. The [unconditional proof](DigitBoundary.lean) of the uniform complex profile and the energy fractions uses the [prime digit density](../RokickiConstantPNT/DigitDensity.lean#L75). The logarithmic height and phase descriptions are interpretations of this profile. [Verification scope](verified-program.md#angular-profile) · [Phase-colored surface](figures/digit-series-surface.png)

## Proof of the profile

Let Aₙ = ∑ⱼ₌₁ⁿ(dⱼ−1/2), so Aₙ/n → 0. Summation by parts inside the disk gives

    F(z) = z/(2(1−z)) + (1−z) ∑ₙ₌₁^∞ Aₙ zⁿ.

For any ε > 0 there is M such that |Aₙ| ≤ εn for all n ≥ M. The terms with n < M contribute a bounded amount to the sum. The remaining absolute sum is at most εr/(1−r)². Consequently δ²∑|Aₙ|rⁿ → 0. When |t| ≤ T, z = r exp(itδ) satisfies |1−z| ≤ (1+T)δ. The contribution of the centered series to δF(z) tends uniformly to zero. The [formal Abel estimate](DigitAbel.lean) bounds $|A_n|$ by $εn+B$ at all indices. The [angular limit](DigitProfile.lean#L21-L86) uses the continuous extension of $(\exp w-1)/w$ to $w=0$. This gives $(1-z)/δ → 1-it$ jointly as $r→1^-$ and the angular parameter approaches $t$. Compactness gives uniformity on bounded intervals. The claimed profile follows since |1−it| ≥ 1.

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

These lower bounds leave the limiting coefficients open. Frequencies
$1/4$ for pairs of ones at all fixed positive lags would give
$E_d/E_0→1/2$ there. The candidate angular probability law puts half its
mass at angle zero and spreads the other half uniformly around the circle.
Pair frequencies alone do not give word frequencies of every length.
