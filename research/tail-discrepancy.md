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

## The sharp coefficient and the limit that follows

Put B(t) = ∑ⱼ₌₀³ 2⁻ʲ h(2ʲt). This piecewise linear function has all its knots at multiples of 1/32. Checking the 33 endpoints gives −1/4 ≤ B ≤ 1/4, with the upper bound attained at numerators 4, 5, 8 and 9. Grouping the full series into blocks of four therefore gives |H| ≤ (1/8)/(1−1/16) = 2/15. At t = 2/15, multiplication by 16 returns to t modulo one and B(t) = 1/4. Hence H(2/15) = −2/15, attaining the bound. This also recovers the value from the published global extremum of T̃. [Galkin and Galkina](https://doi.org/10.20537/vm170102)

For each fixed dyadic t, Dₙ ≥ |Gₓ(t)−t|. First take a lower limit in x at that fixed t, then take the supremum over dyadics. Continuity of H yields 2/15. No estimate uniform in the word length is required for this one-sided bound. A matching upper bound, or a normalized distribution limit *at* the nondyadic threshold 2/15, would require control beyond this fixed-threshold argument. At depth eight the fixed threshold 17/128 already gives coefficient −17/128. At x = 10⁶ the scale (2/15)ηₓ is about 0.02534, while the exact finite discrepancy is about 0.04688. The asymptotic lower limit makes no assertion at any one finite cutoff. [Finite sample and exact certificate](error-and-character-experiments.md#what-a-finite-sample-of-normalized-errors-retains)
