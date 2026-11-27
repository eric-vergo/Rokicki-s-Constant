# The peak at the positive real edge of the disk

Authors: Eric Vergo and OpenAI Codex.

Write δ = 1−r and measure the angle θ from the positive real axis. On the angular scale θ = tδ, the peak in the surface of F has the limiting complex profile

    δ F(r exp(itδ)) → 1/(2(1−it)).

The convergence is uniform for t in each bounded interval. At the center the surface height grows like −log(2δ). At fixed t the height relative to the center tends to −log(1+t²)/2 and the phase tends to arctan(t). The only arithmetic input is the established limiting density 1/2 of the coefficients. The deductions on this page are on paper. [Lean proof using digit density](../RokickiConstantPNT/Errors.lean) · [Phase-colored surface](figures/digit-series-surface.png)

## Proof of the profile

Let Aₙ = ∑ⱼ₌₁ⁿ(dⱼ−1/2), so Aₙ/n → 0. Summation by parts inside the disk gives

    F(z) = z/(2(1−z)) + (1−z) ∑ₙ₌₁^∞ Aₙ zⁿ.

For any ε > 0 there is M such that |Aₙ| ≤ εn for all n ≥ M. The terms with n < M contribute a bounded amount to the sum. The remaining absolute sum is at most εr/(1−r)². Consequently δ²∑|Aₙ|rⁿ → 0. When |t| ≤ T, z = r exp(itδ) satisfies |1−z| ≤ (1+T)δ. The contribution of the centered series to δF(z) tends uniformly to zero. Taylor expansion gives (1−z)/δ → 1−it uniformly on the same interval. The claimed profile follows since |1−it| ≥ 1.

## Fraction of angular mean-square magnitude

For fixed T ≥ 0 the shrinking arc |θ| ≤ Tδ contains a limiting fraction arctan(T)/π of the total integrated squared magnitude. In particular the arc with T = 1 captures one quarter. Taking T → ∞ **after** the radial limit gives one half. Identifying the distribution of the other half on larger angular scales requires more information about the prime digits.

Indeed, integrating the absolutely convergent double series around the circle kills unequal exponents. The angular mean of |F|² is ∑dₙ² r^(2n) = F(r²). Applying the radial result at r² gives δF(r²) → 1/4. For the integral over the arc, change variables to t = θ/δ and use the uniform profile. The integral over the arc multiplied by δ tends to the integral of 1/(4(1+t²)) over [−T,T]. The integral over the full circle multiplied by δ tends to π/2. Their ratio is the stated limit.

## Numerical check at T = 1

| Radius r | Prime digits used | (1−r)F(r) | Fraction of squared magnitude in the arc |
|---|---:|---:|---:|
| 0.9 | 241 | 0.508173 | 0.260029 |
| 0.99 | 2750 | 0.514098 | 0.254925 |
| 0.999 | 29919 | 0.504948 | 0.251532 |
| 0.9999 | 322346 | 0.501470 | 0.250444 |

To reproduce the table, take N = ceil(log(δ·10⁻¹⁰)/log r) odd-prime digits and evaluate the resulting polynomial by Horner's rule. The absolute tail of F is at most r^(N+1)/δ. For the angular numerator use composite Simpson quadrature with 64 equal panels on t in [0,1], multiply by 2δ to account for the angle scale and conjugation, and divide by 2πF(r²). Halving the panel count changes the displayed fractions by less than 3·10⁻¹⁰. This is a numerical comparison of two meshes. The limiting fractions follow from the integral argument above.

An independent calculation generated the coefficients with a segmented sieve. It summed the squared values over equally spaced points on the *whole* circle using an FFT of length greater than the polynomial degree. Discrete orthogonality makes that mean exact for the truncated polynomial up to floating-point error. On the small arc it used 24-point Gauss–Legendre quadrature and summed complex exponentials directly. Both calculations gave 0.260028955, 0.254925450, 0.251532129 and 0.250444429 at the four radii.
