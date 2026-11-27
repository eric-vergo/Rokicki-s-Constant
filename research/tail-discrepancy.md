# The predicted distribution of the normalized errors

Authors: Eric Vergo and OpenAI Codex.

For every odd prime below x, sample the normalized error whose first unused digit belongs to that prime. Write N for the number of samples, Gₓ(t) for their fraction in [0,t), and Dₙ for the star discrepancy. Set ηₓ = log(log x)/log x. Under the Lemke Oliver–Soundararajan prediction for each fixed binary word of prime residues modulo four, every fixed dyadic threshold t satisfies

    (Gₓ(t) − t)/ηₓ → H(t),       H(t) = −T̃(2t)/4.

Here T̃ is the Gray Takagi function of Kobayashi in the 2-periodic normalization of Galkin and Galkina. One consequence is the conditional bound liminf Dₙ/ηₓ ≥ 2/15. This is a paper deduction. The formula for the coefficient as a function of t is independent of the truth of the prime conjecture. [Lemke Oliver and Soundararajan, Main Conjecture](https://arxiv.org/pdf/1603.03720) · [Galkin and Galkina, equations (1)–(2) and Theorem 1](https://doi.org/10.20537/vm170102)

## From pairs of bits to the distribution function

For a binary word w of length L, the first relative coefficient in its predicted frequency is (switches − repeats)/2, counting adjacent bits. Its contribution to the predicted share is this coefficient times 2⁻ᴸ. The coefficients sum to zero over all words, so dividing the individual predictions by their total gives the same first-order coefficient for the empirical frequency. For t = m/2ᴸ, add the first m word shares in binary order. Strict upper endpoints agree with the actual errors because the digits do not terminate.

Write rⱼ(y) = (−1) raised to the jth binary digit of y, with j starting at one. Values at dyadic endpoints do not affect the integrals. Each switch contributes +1 and each repeat contributes −1 to the word score, so the adjacent pair at positions j and j+1 contributes −rⱼrⱼ₊₁. Integrating from zero to t sums its contribution over all of the selected words. Let h be period one, with h(t) = t on [0,1/4], h(t) = 1/2−t on [1/4,3/4] and h(t) = t−1 on [3/4,1]. It is the primitive starting at zero of r₁r₂. Rescaling gives

    H(t) = −(1/2) ∑ⱼ₌₀^∞ 2⁻ʲ h(2ʲt).

The sum terminates for every dyadic t, and the geometric bound gives a continuous extension to all t. In the published convention T̃₀(2t) = 2h(t), giving the stated factor of −1/4. At t = 1/4 one obtains −1/8, directly from the coefficient of the word 00. At t = 1/2 the coefficient vanishes, in agreement with digit density one half.

There is a direct digital-sum check. Number the words from 0 to 2ᴸ−1 and let g(n) be the bitwise exclusive-or of n and ⌊n/2⌋, its reflected binary Gray code. Every Gray bit below the leading position records a change between two adjacent original bits. Thus for L ≥ 1 and t = m/2ᴸ,

    2ᴸ H(t) = ∑ₙ₌₀ᵐ⁻¹ popcount(g(n)) − max(0,m−2ᴸ⁻¹) − m(L−1)/2.

Here popcount counts ones and the maximum subtracts the number of original words with leading bit one. For example the words 00 and 01 have opposite adjacent-pair scores, which cancel at t = 1/2.

## The sharp coefficient and the limit that follows

Put B(t) = ∑ⱼ₌₀³ 2⁻ʲ h(2ʲt). This piecewise linear function has all its knots at multiples of 1/32. A Lean kernel check at the 33 endpoints gives −1/4 ≤ B ≤ 1/4, with the upper bound attained at numerators 4, 5, 8 and 9. Grouping the full series into blocks of four therefore gives |H| ≤ (1/8)/(1−1/16) = 2/15. At t = 2/15, multiplication by 16 returns to t modulo one and B(t) = 1/4. Hence H(2/15) = −2/15, attaining the bound. Lean also checks the four-term evaluation at 2/15 and its period under multiplication by 16 modulo one. The geometric-series deduction on paper recovers the value from the published global extremum of T̃. [Finite certificates](independent-check.lean) [Galkin and Galkina](https://doi.org/10.20537/vm170102)

For each fixed dyadic t, Dₙ ≥ |Gₓ(t)−t|. First take a lower limit in x at that fixed t, then take the supremum over dyadics. Continuity of H yields 2/15. No estimate uniform in the word length is required for this one-sided bound. A matching upper bound, or a normalized distribution limit *at* the nondyadic threshold 2/15, would require control beyond this fixed-threshold argument. At depth eight the fixed threshold 17/128 already gives coefficient −17/128. At x = 10⁶ the scale (2/15)ηₓ is about 0.02534, while the exact finite discrepancy is about 0.04688. The asymptotic lower limit makes no assertion at any one finite cutoff. [Finite sample and exact certificate](error-and-character-experiments.md#what-a-finite-sample-of-normalized-errors-retains)

## The next coefficient and numerical checks

For lag ℓ ≥ 1 put Hℓ(t) = −(1/2)∑ⱼ₌₁^∞ ∫₀ᵗ rⱼ(y)rⱼ₊ℓ(y) dy. Then H₁ = H. The conjectured coefficient multiplying 1/log x in the normalized distribution at a fixed dyadic t is

    J(t) = log(π/2) H₁(t) + ∑ℓ₌₂^∞ Hℓ(t)/(ℓ−1).

For modulus four, the second-order pair coefficient is log(π/2) times its first-order coefficient. Each longer lag ℓ in the Main Conjecture contributes (switches − repeats)/(2(ℓ−1)), now counting pairs separated by ℓ places. Summing over the words below t gives the formula. For a fixed dyadic t, only finitely many terms contribute. For arbitrary t the primitive of rⱼrⱼ₊ℓ has magnitude at most 2⁻⁽ʲ⁺ℓ⁾. Indeed the faster sign completes whole periods before each jump of the slower sign. Consequently |Hℓ| ≤ 2⁻⁽ℓ⁺¹⁾ and the series for J converges uniformly. [Lemke Oliver and Soundararajan, Main Conjecture and equation (5.1)](https://arxiv.org/pdf/1603.03720)

The table gives the root-mean-square error at the 255 interior thresholds m/256. The three models are t, t + ηₓH(t), and t + ηₓH(t) + J(t)/log x. All errors are in units of probability. Two sieves agreed on every one of the 256 word counts at the largest cutoff.

| Prime cutoff x | Uniform | First coefficient | Both coefficients |
|---:|---:|---:|---:|
| 10⁶ | 0.028157 | 0.012354 | 0.006707 |
| 10⁷ | 0.024128 | 0.009772 | 0.004903 |
| 10⁹ | 0.019009 | 0.006840 | 0.003010 |

Reproduce the input with `python3 -B scripts/consecutive_primes.py words --mod 4 --length 8 --range 0:1000000000 --json`. In binary order take the cumulative sums of `observed/tuples`, `c1_share` and `c2_share` before each word. The last two sums are H and J. For a separate calculation of J, the integral of rⱼrⱼ₊ℓ is rⱼ(t) times the distance of 2ʲ⁺ℓ⁻¹t to the nearest integer, divided by 2ʲ⁺ℓ⁻¹. The two methods agreed within 1.4·10⁻¹⁶ at all thresholds. These finite asymptotic models can assign negative mass to rare individual words.

For the entire empirical distribution below 10⁹, a 16-bit histogram leaves 15 candidate bins for the exact maximum. Refining their 12075 points to 64 bits identifies the winning zero-based index 21488264 and its one-based sorted rank 5645904. The star discrepancy is E₂₁₄₈₈₂₆₄ − 5645903/50847533. The 64-bit prefix of that tail is the integer 2614662439321291338, giving a discrepancy of approximately 0.03070520711034318. The 256-bin check above tests the coarse data independently. Exact identification of the maximizing tail uses the finer computation.

A sufficient number-theoretic target for the matching asymptotic Dₙ ∼ (2/15)ηₓ is an aggregate bound on word errors at a slowly growing length L. Take L = ⌈2 log₂(log x)⌉. Suppose that after subtracting both predicted terms, the sum of absolute errors in the 2ᴸ predicted word shares is o(ηₓ). All cumulative errors on this grid are then o(ηₓ). Monotonicity of the empirical distribution bounds Dₙ above by the largest grid discrepancy plus 2⁻ᴸ, and the continuous function J is bounded. This gives the matching upper bound. The fixed-length conjecture by itself provides no such estimate for growing L.

## Nearest-dyadic errors and prime gaps

Write Vₙ = min(Eₙ,1−Eₙ), the distance from 2ⁿρ to the nearest integer. Then 2⁻ⁿVₙ is the distance from ρ to the nearest dyadic rational of denominator 2ⁿ. The least-nonsquare interpretation makes 2⁻ⁿVₙ the best limiting prediction error with n prime tests. The next assertions are on paper. They use the actual binary tails of ρ, which avoid dyadic endpoints by irrationality. [Prime prediction](verified-program.md#what-the-truncation-error-measures-among-prime-moduli)

Let τₙ₊₁ be one if rₙ₊₁ and rₙ₊₂ differ modulo four, and zero otherwise. Put T_N = ∑ₙ₌₀ᴺ⁻¹ τₙ₊₁ and B_N = ∑ₙ₌₀ᴺ⁻¹ Vₙ. For every N ≥ 1,

    (T_N + V₀ − V_N)/3 ≤ B_N ≤ T_N + V_N − V₀,
    3 B_N = N + V₀ − V_N − ∑ₙ₌₀ᴺ⁻¹ max(1−4Vₙ, 0).

Indeed, 2Eₙ = dₙ₊₁ + Eₙ₊₁. The midpoint test for Eₙ₊₁ reads the next bit dₙ₊₂. Thus 2Vₙ equals Vₙ₊₁ when the two bits agree and 1−Vₙ₊₁ when they differ. In either case τₙ₊₁ ≤ 2Vₙ + Vₙ₊₁ and 2Vₙ − Vₙ₊₁ ≤ τₙ₊₁. Summing gives both bounds with their endpoint terms. Alternatively Vₙ₊₁ = min(2Vₙ, 1−2Vₙ), so 2Vₙ + Vₙ₊₁ = 1 − max(1−4Vₙ,0). Summing this identity gives the displayed equality.

In particular, B_N/N tends to zero exactly when the fraction of adjacent odd-prime gaps congruent to 2 modulo four tends to zero. The known lower bound for mixed pairs implies B_N ≫ N^(14/15−ε) for every fixed ε > 0. The equality above gives an unconditional strict upper bound on the limiting upper mean. Maynard's Theorem 3.3 supplies a positive lower proportion η of starts of the word 000 by taking m = 2 and the residue class 1 modulo 4. At every such start Vₙ < 1/8, so the deficit max(1−4Vₙ,0) exceeds 1/2. Consequently limsup B_N/N ≤ 1/3−η/6. Binary normality would give the sharper limit 1/4 by integrating min(x,1−x) on [0,1]. Whether the actual mean has that limit remains open here. [Mixed-pair lower bound](transcendence.md#how-many-mixed-words-can-be-proved-to-occur) · [Maynard, Theorem 3.3](https://arxiv.org/pdf/1405.2593)
