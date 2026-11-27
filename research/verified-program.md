# Theorem and evidence inventory

Authors: Eric Vergo, OpenAI Codex, Claude (Anthropic).

This file lists what the branch `research/general-character` establishes and how firmly. It
lists the conditional inputs and the open questions. It makes no claim of novelty. Many items
are formal versions of classical facts.

**Check levels**

* **A**: one of the 13 declarations in `research/AuditInherited.lean`. At commit `ed87f4e`,
  the declarations were built locally with Lean 4.34.1 and again after the port to 4.36.0. Both runs of `#print axioms` reported exactly `propext`,
  `Classical.choice` and `Quot.sound`.
* **L**: a Lean declaration with this name is present in the source. The project records it as
  sorry-free with standard axioms; its axioms were not printed in the audit.
* **S**: the statement was compared with the primary source linked in the row.
* **C**: a classical theorem, cited from the inherited notes; the primary source was not
  compared.
* **E**: an elementary deduction written out in the notes.
* **N**: a numerical result from `scripts/`, as reported in `research/transcendence-evidence.md`.
* **H**: holds under a stated hypothesis that is not proved or not sourced here.

Notation: `b_k = [p_k ≡ 3 (mod 4)]` (the digits of `ρ`). `S(n)` is the index-scale character sum
and `S*(x) = Σ_{p≤x} χ(p)`.

## Provenance of the sequence

Joseph Biberstine recorded the second binary bit of successive primes in 2004. Removing the term for 2 gives exactly the digits of ρ. Eric Vergo recorded the successive integers formed by concatenating the odd-prime bits in 2023. The repository credits Tom Rokicki with observing the convergence of their normalization. Shiu’s 2000 theorem already implies irrationality because both constant words occur with unbounded lengths. Lemke Oliver and Soundararajan studied the frequencies of words in this same residue stream in 2016. These facts establish prior work on the digits. Priority for studying the specific real value remains undetermined. [Biberstine, A100672](https://oeis.org/A100672) · [Vergo, A362583](https://oeis.org/A362583) · [Shiu](https://doi.org/10.1112/S0024610799007863) · [Lemke Oliver and Soundararajan](https://pmc.ncbi.nlm.nih.gov/articles/PMC4978288/)

## Results for the research program

Lean indices start at zero. Write A_N for the integer formed by the first N digits, S_N = A_N/2^N, and E_N = 2^N(ρ − S_N). The level **K** indicates a theorem in the pinned 4.36 build. `research/AuditExtensions.lean` checks the axiom dependencies of the headline results and fails on an unexpected axiom. **K with input** means that Lean checks the implication with the stated premise. **K33** marks a closed theorem compiled against the external consecutive-primes proof on its pinned Lean 4.33 environment. Both environments check the branch’s own mathematical definitions. The external audit reports only the same three standard axioms.

| Result | Status | Lean declaration or module |
|---|---|---|
| The last bit of floor(2^(n+1)ρ) is the indicator that odd prime n is 3 mod 4. It determines both the race lead and each adjacent gap mod 4. | K | `Real.nat_floor_two_pow_succ_mul_rokickiConstant_mod_two`, `RokickiConstant.primeRaceLead_eq_sum`, `oddPrime_succ_sub_mod_four` |
| 0 < ρ − S_N < 2^(−N) for every N, including N = 0. E_N equals the binary tail and the fractional part of 2^Nρ. | K | `General/Decoding.lean` |
| For a strict interval (l,u) scaled by 10^m, truncation is certified exactly when floor(l) = ceil(u) − 1. For half-up rounding, shift both endpoints by 1/2. An interior boundary permits both answers. | K | `General/DecimalCertification.lean` |
| The j-th coordinate records bit j of each odd prime. Coordinate 0 equals 1 by its all-ones expansion, coordinate 1 equals ρ. Coordinates up to k−1 recover the residue mod 2^k and the whole prime when it is below 2^k. | K | `General/BitCoordinates.lean` |
| For q ≥ 1, (a,q) = 1 and 0 ≤ a < q the count below x times log(x)/x tends to 1/φ(q). The first N odd-prime digits have average tending to 1/2. | K | `PNT.tendsto_classCount_mul_log_div`, `PNT.tendsto_rokickiDigit_mean` |
| The average of E_N tends to 1/2, the Nth root of ρ − S_N tends to 1/2, and its base-two log divided by N tends to −1. | K | `RokickiConstantPNT/Errors.lean` |
| For the mean of E₀ through Eₙ₋₁, every sample with 1 ≤ n ≤ 2941 lies strictly above 1/2. The sample with n = 2942 lies strictly below. Its last odd prime is 26833. | K on Lean 4.36.0 | [First crossing and prime certificate](FirstMeanCrossing.lean) |
| For each ε > 0, for all sufficiently large N and **every** integer a, the distance from ρ to a/2^N exceeds 2^(−(1+ε)N). The proof uses positive density for both bits and bounds the distances to both endpoints. | K | `PNT.eventually_lt_abs_rokickiConstant_sub_dyadic` |
| If an integer interval of length H after the first unused prime meets both classes modulo four, then every dyadic approximation k/2ⁿ has error at least 2^(−n−H−1). For good interval starts up to X−H, their count is at most H times the number of adjacent changes beginning by X. | K on Lean 4.36. The almost-all exponent 1/15+ε combines this implication with Koukoulopoulos on paper. | [Finite transfers](../RokickiConstant/General/PrimeTransitions.lean) · [Analytic deduction](transcendence.md#how-many-mixed-words-can-be-proved-to-occur) |
| The countable family of odd-prime bit coordinates, including 1 and ρ, is rationally linearly independent. The same holds for the streams formed by products of any finite sets of positive bit positions. At most d−1 positive-index coordinates can lie in a fixed degree-d real number field. | K33 unconditionally. The 4.36 core states its prime-run input explicitly. | [Unconditional coordinate results](external/CoordinateIndependence.lean) |
| The prime series of Erdős problem 251 equals 1 + (1/2)∑ⱼ2ʲρⱼ. Keeping two bits gives 3/2 + ρ. Keeping any fixed k ≥ 2 gives an irrational section, and the sections converge to the full series. | K for reassembly and convergence, K33 for all finite sections. Irrationality of the full series remains open. | [Series and limit](../RokickiConstant/General/ErdosPrimeSeries.lean) · [Finite sections](external/ErdosPrimeSeries.lean) |
| For q dividing 2ᵐ−1 with m odd, the nearest error on the grid of denominator q·2ᴺ has Nth root tending to 1/2. For every ε > 0, the lower bound 2^(−(1+ε)N) holds eventually for every integer numerator. | K | [Odd-period approximation of ρ](../RokickiConstantPNT/OddPeriodApproximation.lean) |
| For every fixed q ≥ 1 and integer base b ≥ 2, the upper limit of the Nth root of the nearest error on denominators q·bᴺ is 1/b for every irrational real, including ρ. In base two the full limit follows if the waiting time to a fixed word of L zeros followed by one is o(N), with 2q ≤ 2ᴸ. | K for the upper limit and the conditional full limit. | [Grid approximation](../RokickiConstant/General/GridApproximation.lean) |
| Normality in base two, uniform distribution of E_N and equidistribution of all words of consecutive prime residues mod 4 are equivalent. | K (equivalences). All three properties remain open. | `Real.isUniformlyDistributedModOne_binaryTail_rokickiDigit_iff_isNormal`, `Real.isNormal_rokickiConstant_iff_consecutivePrimesEquidistributed` |
| The words 01, 10 and 11 occur infinitely often. Both 010 and 101 have explicit finite witnesses. For every L at least L+1 distinct words of length L occur. | K | `General/PrimeWords.lean`, `General/Dilation.lean`, `General/BlockComplexity.lean` |
| For every L ≥ 1 the number p(L) of distinct prime-digit words increases by at least two at the next length. The integer p(L) − 2L tends to +∞. | K33 unconditionally. The Lean 4.36 proof takes the prime-run hypothesis modulo four. | [Word-count proof](../RokickiConstant/General/FactorComplexity.lean) · [Closed statements](external/BlockComplexity.lean) |
| E_N has lower limit zero and upper limit one. Arbitrarily long monochromatic words occur with a change at either end, arbitrarily far out. | K33 for both extrema. The 4.36 core proves the run-boundary implication from `ShiuHypothesis 4`. | `ShiuHypothesis.rokickiTail_extrema`, `ShiuHypothesis.rokicki_run_boundaries` |
| Bounded, nonnegative integral weights with arbitrarily long zero runs and recurrent positive terms give an irrational base-b sum. Weights may exceed the base. | K | `irrational_tsum_div_pow_of_zero_runs` |
| For rational weights on the units modulo q and b ≥ 2, the constant is rational iff all weights agree. Every relation with the constant 1 is a multiple of the sum of all class indicators = 1/(b−1). | K33 for every q ≥ 3. The 4.36 core checks the implication from `ShiuHypothesis q`. The two-unit case for q ≥ 3, in particular q = 4, is also unconditional in 4.36. | `General/WeightedResidues.lean`. The coprime-prime enumeration starts at its least element and eventually agrees with the all-prime enumeration with a fixed index shift. `Real.unitClassConstant_four_three_two` gives the original ρ. |
| For a character of any order, a rational encoding gives a rational sum iff it is constant on the image of the units. For the quartic character mod 5 taking 2 to i, the three numbers 1, Re Z and Im Z are linearly independent over ℚ. | K33 for both theorems. The 4.36 core separately proves both implications from the prime-run input, the character order, and its normalization. | `ShiuHypothesis.character_encoding_rational_iff`, `General/Quartic.lean` |
| F converges absolutely exactly on the open unit disk, F(1/b) gives the base-b constant, and F is nonrational over ℂ. No identity F(z) = P(z) + G(z^d) holds as formal series for any polynomial P, any series G and any integer d ≥ 2. | K | `General/GeneratingSeries.lean`, `General/NaturalBoundary.lean`, `General/Dilation.lean` |
| The only polynomials A, B, C of degree at most eight with A(z)F(z) + B(z)F(z²) = C(z) are the three zero polynomials, over every field of characteristic zero. | K | `General/MahlerTest.lean` |
| For any positive modulus and any nonprincipal Dirichlet character, all-prime partial sums have unbounded distance from every affine function of the index. For nonreal characters every nonzero real projection has this property. The weight argument holds in any real normed space. | K with prime-run input; K33 unconditionally. | [Weighted discrepancy](../RokickiConstant/General/RunDiscrepancy.lean) · [Seven closed statements](external/RunDiscrepancy.lean) |
| Every integer base b ≥ 2 fails to generate the digits of ρ or the coefficients of F by a finite automaton reading the index. Both reading directions are covered. | K33 unconditionally. The Lean 4.36 corollary takes Shiu’s theorem modulo four. | [Finite-state proof](../RokickiConstant/General/Automatic.lean) · [Closed prime theorems](external/Nonautomatic.lean) |
| For every prime p, the series obtained by reducing F modulo p is transcendental over 𝔽ₚ(X). This holds for any binary coefficient sequence with a positive limiting mean and zero runs of every length. | K33 unconditionally for F, including its zero constant term. | [Lean statements and proofs](external/Christol.lean) |
| Over any characteristic-zero field K, F is transcendental over K(X). All the series 1, F(X), F(Xᵖ), F(X^(p²)), … are linearly independent over K(X) for each prime p. This excludes inhomogeneous linear Mahler equations of every order in all prime-power bases. | K33 unconditionally. | [Characteristic-zero prime series](external/CharacteristicZero.lean) · [Transfer from positive characteristic](../RokickiConstant/General/ReductionModP.lean) |
| For k = pᵉ, a nonzero polynomial relation over K(X) between U = F(X) and V = F(Xᵏ) must have U-degree at least k. This allows arbitrary V-degree. | K33 for the prime series, via independence of the mixed powers UⁱVʲ for 0 ≤ i < k. | [Mixed powers](external/CharacteristicZero.lean) |
| Over any characteristic-zero field F satisfies no linear Mahler equation in any integer base, of any finite order or polynomial degree. | K33 for prime-power bases. For all bases there is a paper deduction using the height-gap theorem. | [Run obstruction, proof and hypotheses](transcendence.md#a-run-obstruction-to-automaticity-and-mahler-equations) |
| F has a singularity at 1. A natural boundary means failure of analytic continuation from inside the disk across **every** point of the unit circle. | K at 1 in the core. **Unconditional in Lean 4.36** for the entire circle with the separately built external proof. | `not_hasAnalyticContinuationAt_digitSeries_one`, `hasNaturalBoundary_digitSeries_rule30` in [the external adapter](external/Szego.lean) |
| For every integer A and 247 ≤ Q < 1749, the error of A/Q exceeds Q^(−7/3). The general cylinder bound also checks the deduction from integer growth bounds at a pair of adjacent convergents. | K, including the actual 26 prime bits in the concrete bound. | [Continued-fraction bounds](../RokickiConstant/General/ContinuedFractionBounds.lean) |
| For even Dirichlet characters modulo a prime p, the second-order coefficient summed over any two fibers equals the first-order coefficient times log(2π/p). | K with the three published identities for the coefficient matrix as premises. The prediction for actual prime counts is conjectural. | [Even-character aggregation](../RokickiConstant/General/CharacterBias.lean) · [Derivation, scope and longer words](higher-order.md#bias-coefficients-for-even-characters-of-prime-modulus) |
| At prime modulus p, for any binary partition into sets of sizes a and b, the two directed cross-class corrections each have coefficient ab·log(2π/p)/(2(p−1)²) in the predicted shares. Both repeat coefficients are the negative of that value. | K for the rank-matrix row sum and the binary-cut implication from the symmetric coefficient identities. The count asymptotic is conjectural. | [Lean proofs](../RokickiConstant/General/CharacterBias.lean) · [Quadratic comparisons at four moduli](higher-order.md#two-classes-including-odd-quadratic-characters) |
| Consecutive primes coprime to five, including quadratic and quartic character transitions. All sixteen exact counts below one billion compared with the first-order, second-order and refined integral predictions. | N. Independent sieves agree on every cell. The models use the Lemke Oliver–Soundararajan conjecture. | [Counts, model errors and published benchmarks](error-and-character-experiments.md#all-primes-below-one-billion) |
| The class-indicator generating series of the primes coprime to q are linearly independent over K(X) for every field K. Replacing any one class series by 1 preserves independence. | K33 unconditionally for q ≥ 1. The 4.36 theorem takes Shiu as a premise. | [Unconditional statements](external/ClassSeries.lean) · [Finite-alphabet proof](../RokickiConstant/General/ClassSeries.lean) · [Proof](higher-order.md#linear-independence-of-the-class-series-over-rational-functions) |
| At every integer base b ≥ 2 the actual complex sums for all distinct K-valued Dirichlet characters modulo q ≥ 1 are linearly independent over the imaginary quadratic field K. A K-valued weight sums to an element of K exactly when constant. For formal character series, independence holds over K(X) for every field K. | K33 unconditionally. The 4.36 theorems take Shiu as a premise. Includes explicit fields ℚ(i) and ℚ(√−3). | [Closed theorems](external/CharacterSeries.lean) · [Proof and hand checks](higher-order.md#character-sums-at-the-actual-inverse-integer-bases) |
| Exact dyadic-bin counts, finite biases and 116441 certified continued-fraction partial quotients from 400000 bits | N | [Cutoffs, exact counts and reproduction commands](error-and-character-experiments.md) |

The inherited quadratic theorem covers every nonprincipal quadratic character, including imprimitive ones. Its encoding is a map ℂ → ℕ bounded by b−1 and must separate +1 and −1. The cubic theorem assumes χ ≠ 1 and χ³ = 1. For the irrationality conclusion, the digit assigned to 1 must differ from that of each other cube root of unity. The two nonidentity roots may share a digit. The character-sum conclusion excludes O(n^(1/3−ε)) for every ε > 0.

## 1. Unconditional theorems

| # | Statement | Level | Lean name (file) |
|---|---|---|---|
| 1.1 | `ρ` is irrational; `S` is not bounded and not `c·n + O(1)` for any quadratic nonprincipal `χ` | A | `rho_irrational` (`Comparator/Solution.lean`); `IsQuadratic.not_exists_norm_sum_le`, `IsQuadratic.not_exists_norm_sum_sub_mul_le` (`CharacterSums.lean`) |
| 1.2 | Same digits, any base `b ≥ 2`; quadratic digit encodings; Legendre constants | A | `irrational_rokickiConstantBase`, `IsQuadratic.irrational_tsum`, `irrational_legendreConstant` (`Irrational.lean`) |
| 1.2′ | Residue constants for `q ≥ 3` | L | `irrational_residueConstant` (`ResidueConstant.lean`) |
| 1.3 | Linear case excluded for every nonprincipal `χ` (complex slope) | L | `not_exists_norm_sum_sub_mul_le` (`HigherOrder.lean`) |
| 1.4 | Order 3: `S ≠ O(n^{1/3-ε})`; cubic digit constants irrational | A | `not_isBigO_rpow_one_third_sub_of_pow_three`, `irrational_tsum_of_pow_three` (`HigherOrder.lean`) |
| 1.4′ | Order 3: `S` unbounded; cubic residue constants irrational | L | `not_exists_norm_sum_le_of_pow_three`, `irrational_cubicResidueConstant` (`HigherOrder.lean`) |
| 1.5 | Quadratic `χ`: `|S| ≠ O(n^{1/2-ε})`; `S* ≠ O(√x/(log x)^A)` for `A > 1`; digit imbalance of `ρ` likewise | L | `not_isBigO_rpow_one_half_sub`, `not_isBigO_primesBelow_rpow_div_log_rpow`, `not_isBigO_card_rokickiDigit_rpow_div_log_rpow` (`Oscillation.lean`) |
| 1.6 | Landau's theorem (Laplace/Mellin form); one-sided `S* < -C√x/(log x)^A` infinitely often, `A > 1`; ones of `ρ` outnumber zeros by `> C√n/(log n)^A` infinitely often, `A > 1/2` | L | `exists_lt_integrable_exp_neg_mul`, `frequently_re_sum_primesBelow_lt_rpow_div_log_rpow`, `frequently_card_rokickiDigit_one_sub_card_zero_gt` (`Landau.lean`) |
| 1.7 | A single class `[p_k ≡ a (mod q)]`, `q ≥ 3`: its constants are irrational | A | `irrational_classConstant` (`SingleClass.lean`) |
| 1.7′ | The same digit sequence is not eventually periodic | L | `Nat.not_eventuallyPeriodic_nthPrime_modEq` (`SingleClass.lean`) |
| 1.8 | Unions of unit classes with odd size `|A|`: constants irrational | A | `irrational_unionConstant_of_odd` (`Unions.lean`) |
| 1.8′ | Odd unions not eventually periodic; pairs `{1, a}` with `a` a square | L | `Nat.not_eventuallyPeriodic_nthPrime_mem_of_odd`, `Nat.not_eventuallyPeriodic_nthPrime_mem_one_pair_of_isSquare` (`Unions.lean`) |
| 1.9 | Rates: `π(x; q, a) − π(x)/φ(q) ≠ O(√x/(log x)^β)`, `β > 1`, every class and every odd union | L | `Nat.not_isBigO_card_primesBelow_modEq_sub_rpow_div_log_rpow` (`SingleClassRate.lean`) |
| 1.10 | A periodic stretch of digits gives a rational approximation | A | `exists_abs_tsum_sub_div_le_of_periodic` (`Diophantine.lean`) |
| 1.10′ | `π(2x) ≤ 28 π(x)` for `x ≥ 6`; digits versus dyadic approximation | L | `Nat.primeCounting_two_mul_le`, `one_div_two_pow_le_abs_tsum_sub_div_two_pow` (`Diophantine.lean`) |
| 1.11 | Rokicki digits at factorial positions give a Liouville, hence transcendental, number | L | `liouville_rokickiLacunary`, `transcendental_rokickiLacunary` (`Lacunary.lean`) |
| 1.12 | Beatty digits non-periodic for irrational `α`; squarefree words modulo 4; two-squares square and prime digits | L | `irrational_beattyConstant` (`Beatty.lean`); `exists_squarefreeNth_mod_four_eq`, `irrational_squarefreeConstant`, `irrational_sumTwoSqSquareConstant`, `irrational_sumTwoSqPrimeConstant` (`TwoSquares.lean`) |

What 1.1–1.6 do **not** say: none of them gives a sign change of `S`. "Unbounded" and `Ω₋` are
both compatible with `S ≤ 0` for all large `n`. Sign changes need `Ω₊`, which needs nonreal zeros
of `L(s, χ)` (`landau.md` §5).

## 2. Conditional theorems (the hypothesis is a Lean `Prop`)

| # | Conclusion | Hypothesis | Status of hypothesis | Level | Lean name |
|---|---|---|---|---|---|
| 2.1 | `|ρ − a/2^m| ≥ 2^{-(28m+55)}` | `BreuschFour` (a prime of each class mod 4 in `(x, 2x]`, `x ≥ 7`) | theorem (Breusch 1932), C; not in Mathlib | L | `one_div_two_pow_le_abs_rokickiConstant_sub_of_breuschFour` |
| 2.2 | `ρ` normal in base 2 | `ConsecutivePrimesEquidistributed 4` | open; predicted by a uniform form of the Hardy–Littlewood conjecture, not known to follow from its fixed-tuple form | A | `Real.isNormal_rokickiConstant_of_consecutivePrimesEquidistributed` |
| 2.3 | Even unions with `ν(A) ≠ |A|`: constants irrational | `ChowlaHypothesis q` (`L(1/2, χ) ≠ 0` for nonprincipal `χ` mod `q`) | open in general | A | `Real.irrational_unionConstant_of_chowla` |
| 2.3′ | The same digit sequences not eventually periodic | as 2.3 | as 2.3 | L | `Nat.not_eventuallyPeriodic_nthPrime_mem_of_chowla` |
| 2.4 | Two-squares parity digit not eventually periodic; its constant irrational | `B(n)√(log n)/n → K > 0` | theorem (Landau 1908), C; not in Mathlib | L | `irrational_sumTwoSqParityConstant_of_landau` |

The `ChowlaHypothesis` docstring attributes the all-characters statement to Chowla; whether
Chowla's conjecture was stated for real characters only has not been compared with a source.

## 3. Literature inputs about the digits

| # | Claim | Level | Source and exact scope |
|---|---|---|---|
| 3.1 | `S(n)` changes sign infinitely often | C | Littlewood 1914 |
| 3.2 | Logarithmic density `≈ 0.9959` of `π(x;4,3) > π(x;4,1)` | C | Rubinstein–Sarnak 1994, **under GRH + LI** |
| 3.3 | For every `q ≥ 3`, every unit class `a` mod `q` and every `L`, some `L` consecutive primes all lie in class `a` | S | D. K. L. Shiu, *Strings of congruent primes*, J. London Math. Soc. 61 (2000), <https://doi.org/10.1112/S0024610799007863>. For `ρ`: `0^L` and `1^L` occur for every `L` |
| 3.3′ | Such strings with bounded span | S | For length m ≥ 2, modulus q ≥ 3 and (a,q) = 1, the span is at most q C_m, where C_m depends only on m. [Banks, Freiberg and Turnage-Butterbaugh, Corollary 3](https://arxiv.org/pdf/1311.7003) |
| 3.4 | For fixed length and a prescribed reduced class, strings of consecutive primes all in that class have positive lower proportion | S | J. Maynard, *Dense clusters of primes in subsets*, <https://arxiv.org/abs/1405.2593> |
| 3.5 | Runs starting near index n have length ≤ n^(7/12+ε) for every ε > 0 and large n | S + E | Specialization of Maynard, Theorem 3.4, with fixed admissible forms of slope four. The scaling argument is in [the transcendence note, §4](transcendence.md). [Primary source](https://arxiv.org/pdf/1405.2593) |
| 3.6 | Digit `1` has frequency `1/2` | K | `RokickiConstant.PNT.tendsto_rokickiDigit_mean` |
| 3.7 | Consecutive-prime pattern frequencies `φ(q)^{-r}(1 + c₁(log log x)/log x + …)` and the bias between patterns | conjecture, S | R. J. Lemke Oliver, K. Soundararajan, *Unexpected biases in the distribution of consecutive primes*, <https://arxiv.org/pdf/1603.03720>: Main Conjecture and Conjecture 1.3, derived from Hardy–Littlewood; conditional, not theorems. The finite-range bias is observed (N) |
| 3.8 | Recurrent mixed patterns for squarefree moduli | S | C. F. Lau, *Residue class patterns of consecutive primes*, [Acta Arithmetica, published online October 2026](https://doi.org/10.4064/aa240925-22-9), [preprint](https://arxiv.org/abs/2409.12819). For squarefree `q`, any sufficiently long prescribed list of classes contains a shorter ordered pattern of blocks, with block multiplicities bounded by `⌈log m⌉` (`m` as in the abstract), that recurs among consecutive primes. The abstract notes that Shiu with Dirichlet already gives at least `m·φ(q)` recurrent patterns. It does not assert that arbitrary words occur, and `4` is not squarefree, so it does not apply to modulus `4` as stated |

## 4. Elementary consequences recorded in the notes

| # | Statement | Level |
|---|---|---|
| 4.1 | For every `L ≥ 2`, the words `0^{L-1}1`, `10^{L-1}`, `1^{L-1}0`, `01^{L-1}` occur infinitely often in `(b_k)`. This follows from 3.3 and non-periodicity (1.1): every maximal run is finite and borders the other digit. All four length-2 words, and six of the eight length-3 words, are covered; `010` and `101` are not | K with input 3.3, `ShiuHypothesis.rokicki_run_boundaries` |
| 4.2 | `010` and `101` occur at least once: `p = 3, 5, 7` give `101`, and `p = 29, 31, 37` give `010` | K, `rokickiDigit_word_010` and `rokickiDigit_word_101` |
| 4.3 | Subword complexity p(n) ≥ n + 1; with both prime-run theorems, p(n) − 2n → +∞. | K for the first bound. K33 for the stronger result, [closed theorem](external/BlockComplexity.lean). |
| 4.4 | Dyadic exponent: `|ρ − a/2^m| ≥ 2^{-(m + m^{7/12+ε})}` for large `m` | E (from 3.5, `transcendence.md` §4), outside the Lean build |

The word-count proof has a published analogue in Dykstra, Ormes and Pavlov, §4.2. They count words with two possible following letters and use a constant block bounded by a change to gain an extra word at infinitely many lengths. The branch proves the binary statement directly for the one-sided sequence. Their Theorem 1.2 gives a stronger upper-limit lower bound under recurrence of a transitive point in a two-sided subshift with a prescribed finite number of minimal subsystems. Recurrence of every observed prime word would be an additional number-theoretic input. [Primary paper, Theorem 1.2 and §4.2](https://cs.du.edu/~rpavlov/DOPpaper.pdf)

## 5. Numerical evidence (N; `research/transcendence-evidence.md`)

* PSLQ: no integer polynomial relation of degree `≤ 12` below the reported height bounds.
* Continued fraction: Gauss–Kuzmin, Khinchin and Lévy statistics consistent with a generic
  number.
* `S*(x) < 0` for `99.78%` of integers `x ≤ 15485867`; first `S* > 0` at `x = 26861`, which is
  index `n = 2946` in the scale used by `oscillation.md` and `landau.md`.
* Repeat probability of consecutive digits `≈ 0.437` at `10^6` digits (the LOS bias).

## 6. External formalizations

* The external Lean 4.33 proof of the Banks–Freiberg–Turnage-Butterbaugh bounded-span theorem implies Shiu’s prime runs. The local adapter checks the closed weighted classification, linear relations, character encodings, quartic independence and the extrema of the original errors. The classification adapter checks nine axiom reports. The discrepancy adapter checks seven more. The nonautomaticity adapter checks six declarations for the digits and the generating series. Three further declarations cover the growth of block complexity. Six declarations check the independence of the class series over rational functions, with both prime-enumeration conventions and the original binary coefficients. Nine more check character independence at actual inverse bases, constant-weight classification over imaginary quadratic fields and formal character-series independence. The [joint input theorem](external/PrimeDigitInputs.lean) checks density one half and arbitrarily long zero runs for the same zero-indexed sequence. It compiles this branch’s density proof against the pinned upstream Wiener module. All of these checks report only the standard three axioms. Redistribution rights for the external implementation are unclear. Verification compiles the pinned upstream code in a separate local checkout. [Upstream theorem](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Util/MaynardTao/BFT/Result.lean) · [Combined theorems](external/Shiu.lean) · [Local commands](../RESEARCH.md)

* Szegő's theorem (a power series with finitely many distinct coefficients is rational or has
  the unit circle as natural boundary) is formalized in Lean in
  `WolframInstitute/Rule30PrizeKit`, revision `fe21c6e1d73fe7cc27072bdd764d0242c99fb727`. No
  licence permitting redistribution has been verified. The local check compiles the original source without changes and audits the combined Lean 4.36 theorem. [Pinned source](https://github.com/WolframInstitute/Rule30PrizeKit/tree/fe21c6e1d73fe7cc27072bdd764d0242c99fb727/equivalents) · [Checker](external/check-szego.py)

* The finite-field theorem uses the general Christol equivalence in `WolframInstitute/Rule30PrizeKit`, revision `d449384ea027f29c4f944bae7c0e3681113567b6`. All 16 upstream modules compile unchanged with the prime proofs on Lean 4.33. The axiom check includes the exact unconditional theorem for arbitrary prime p. The source verifier records content digests and keeps upstream source in the ignored local build directory. [Pinned equivalence](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d449384ea027f29c4f944bae7c0e3681113567b6/equivalents/Rule30Equivalents/Christol.lean) · [Primary theorem](https://www.numdam.org/articles/10.24033/bsmf.1926/)

## 7. Open questions

1. Does every `0/1` word occur in `(b_k)`, and does each occur infinitely often? 4.1 covers the
   run-boundary words; for `010` and `101`, occurrence is known (4.2) but infinite recurrence is
   not covered by 3.3, 3.4, 3.8 or 4.1.
2. Does any word of length `≥ 2` have a limiting frequency? Is `ConsecutivePrimesEquidistributed 4`
   true, even for `L = 2`?
3. `Ω₊` and sign changes of `S` within this framework (needs zeros of `L(s, χ)`).
4. For individual characters of order at least four, how large must the discrepancy be as a function of the prime index? Prime runs rule out bounded discrepancy for every nonprincipal character. [Run argument](higher-order.md#a-prime-run-proof-for-individual-characters-of-every-order)
5. Irrationality measure: is `μ(ρ) < ∞`? Is `μ(ρ) = 2`?
6. Transcendence of `ρ`: no applicable criterion is known.
7. For even unions with `ν(A) = |A|`, which prime-counting discrepancy bounds hold? The classification settles irrationality for every nonempty proper union of reduced residue classes. The parity argument for quantitative bounds covers a narrower family.

For every fixed L ≥ 1 and either bit a, the words aᴸ(1−a) and (1−a)aᴸ each have at least a constant times X^(14/15−ε) starting primes below X for every ε > 0 and sufficiently large X. This is a deduction on paper from Maynard's Theorem 3.3 and Koukoulopoulos's Theorem 1.3 with Q = 4. Counting each completed transition once requires controlling the number of short intervals that witness it. Positive lower proportion for either mixed pair remains a separate target. [Counting argument and hypotheses](transcendence.md#how-many-mixed-words-can-be-proved-to-occur)

### Follow-up targets

| Question | Evidence that would settle the next step |
|---|---|
| Which quantitative discrepancy bound follows from runs of growing length? | Combine the exact two-endpoint inequality with Maynard’s Theorem 3.3 for m growing with x. Specify the dependence on the character, the projection and the drift. |
| How quickly does p(L) − 2L grow? | The divergence proof counts 01ʳ at realized lengths r of maximal one-runs. A quantitative count of distinct such lengths up to L would bound the excess explicitly. Whether p(L)/L diverges remains open. |
| How frequently do the normalized errors approach the ends of the interval? | For fixed L, Maynard’s Theorem 3.3 gives positive lower proportion for each of the constant residual words of length L. Transfer this quantitative input to the two extreme dyadic bins of width 2⁻ᴸ. The size of each bin’s limiting frequency remains an open question. [Primary theorem](https://arxiv.org/pdf/1405.2593) |
| What does the radial spike in the plot measure? | The profile on angles t(1−r) is 1/(2(1−it)) after multiplying F by 1−r. The arc with |t| ≤ 1 captures one quarter of the squared magnitude in the limit. The uniform profile and fraction are Lean targets. [Proof and numbers](boundary-profile.md) |

The disk plot also suggests an angular test. With Haar probability measure on the circle, Parseval gives the exact mean square of the centered series F(z) − z/(2(1−z)) at radius r as r²/(4(1−r²)). Each squared coefficient equals 1/4. For the uncentered series the mean square is F(r²). A stronger target is the weak limit of (1−r²)|F(reⁱᵗ)|² times Haar measure. Under binary normality, the zero-lag digit product has mean 1/2 and each positive-lag product has mean 1/4. Their Abel means suggest the limiting measure (δ₀ + Haar)/4, where δ₀ is the point mass at angle zero. The two-point statistics alone would give this prediction; higher word frequencies would still require separate tests.

A further target for the **original real number** is the exponential rate of approximation by fractions with denominator q·2ⁿ for each fixed odd q. A fixed zero word starting sufficiently close after position n separates the binary tail from every nonintegral multiple of 1/q. Maynard’s short-interval theorem and a fixed admissible tuple give the required word on paper. The proof, the dependence on q and the two formal targets are in the [fixed-denominator note](transcendence.md#fixed-odd-factors-in-dyadic-denominators).

For each divisor q of 2ᵐ−1 with m odd, digit density alone suffices for the exponential rate Dₙ(q)^(1/n) → 1/2. Any repeating word of odd length has digit mean separated from 1/2. An excessively close approximation would copy that word along a block of length proportional to n. The first case beyond dyadic denominators is q = 7. The general and prime-specific statements are checked in Lean 4.36. [Proof and scope](transcendence.md#an-infinite-family-accessible-from-digit-density-alone)

Over any field K, the class-indicator formal series satisfy a stronger linear independence statement over K(X). After omitting one class, its long runs give arbitrarily long zero blocks in any polynomial combination of the other series. Removing common factors of X−1 ensures another class supplies nonzero terms. A rational recurrence cannot exhibit both. Lean 4.36 checks the finite-alphabet theorem. The separate Lean 4.33 build checks the actual prime family with Shiu supplied. [Argument and character corollaries](higher-order.md#linear-independence-of-the-class-series-over-rational-functions)

The normalized errors have further accumulation points accessible from Shiu alone. Take arbitrarily late zero runs of length j preceded by a one. The binary tail beginning at that one lies between 1/2 and 1/2 + 2⁻⁽ʲ⁺¹⁾, so 1/2 is a subsequential limit. Going back k−1 digits and choosing a fixed preceding word along a subsequence gives a limit a/2ᵏ for some odd 0 < a < 2ᵏ, for every k ≥ 1. This forces infinitely many distinct interior limits. Determining which numerators occur at a given level is a finer question about the words bordering long runs. [Run-boundary input](../RokickiConstant/General/PrimeWords.lean)

The odd-period hypothesis in the digit-density theorem has a sharp converse on paper. For each odd q with even order of 2, a balanced rational orbit admits sparse digit changes giving a Liouville number of digit density 1/2, exceptionally close to grids of denominator q·2ᴺ. The counterexamples describe the limitation of this input. [Construction and formal targets](transcendence.md#which-denominator-grids-can-digit-density-alone-control)

### A noninteger base with a contracting conjugate

A candidate extension of the base classification replaces the integer base by a real Pisot number β. This means β is an algebraic integer greater than one and every other conjugate has magnitude less than one. The target is that a finite weight function with values in K = ℚ(β) gives a prime-residue sum in K exactly when it is constant. This includes base φ = (1+√5)/2, where the claim for the original digits is F(1/φ) ∉ ℚ(√5). An independent review checked the norm bound and the strict tail argument. Lean verification remains open.

For the argument, subtract the smallest weight from every weight. This shifts the sum by an element of K. Suppose the resulting sum x belongs to K. Choose a positive integer D such that Dx and all the scaled weights Dw are algebraic integers. The normalized tail after N digits is

    T_N = βᴺ Dx − ∑ₙ₌₁ᴺ Dwₙ βᴺ⁻ⁿ.

Each T_N is an algebraic integer in K. For any nonidentity embedding σ of K, the magnitude of σ(T_N) is at most |σ(Dx)| + max_w |σ(Dw)|/(1−|σ(β)|). This follows from the displayed finite sum. If T_N is nonzero, its field norm is a nonzero integer. Taking the product of the bounds over the other embeddings therefore gives a positive uniform lower bound on |T_N|. On the real side, a recurrent positive weight makes every T_N strictly positive. A run of L minimum weights beginning immediately after N gives T_N ≤ D·max_w(w)·β⁻ᴸ/(β−1). Arbitrarily long runs contradict the lower bound. For constant weight w the sum is w/(β−1).

For φ the other embedding sends φ to (1−√5)/2. The norm of an integer combination a+bφ is a²+ab−b², so the lower-bound argument can first be checked using two real embeddings and integer arithmetic. Prescribed prime digits in a noninteger base need not be greedy. The finite-tail argument above uses their actual order. Related literature on the greedy expansion is discussed by Akiyama. [Pisot numbers and the greedy algorithm](https://math.tsukuba.ac.jp/~akiyama/papers/BETAorg2.pdf)

For a numerical check at this base, the first 100 odd primes end at 547. Their partial sum is 759006063933586502299 − 469091545178232170258φ. The geometric bound on the remainder is φ⁻⁹⁹. Comparing both endpoints in ℤ[φ] by squaring gives 1.06777061596673416848 < F(1/φ) < 1.06777061596673416849.

### Negative and complex integer bases

There is a different argument on paper for integer bases B ≤ −2. For a finite rational weight function on the reduced residues, the value of the series at 1/B is rational exactly when the weights are constant. With B a Gaussian integer satisfying |B| > 1 and |B−1| > 1, the same argument applies to weights in ℚ(i) and membership in ℚ(i). In particular it predicts F(i/2) ∉ ℚ(i), since B = −2i qualifies. The targets concern prescribed prime coefficients, which can take arbitrary weights. The digit algorithms for negative bases studied by Ito and Sadahiro give a different way of assigning digits. [Ito and Sadahiro](https://doi.org/10.1515/INTEG.2009.023)

Here is a proof covering both ℤ and ℤ[i]. Shift every weight by one fixed weight, clear the denominators, and divide by the greatest common divisor of the resulting weights. For nonconstant weights this gives integral weights with one zero and greatest common divisor one. If the sum belongs to the fraction field, every normalized tail belongs to one fixed denominator lattice, by the recursion Tₙ₊₁ = BTₙ − wₙ₊₁. The tails are bounded by the convergent geometric series, so they take finitely many values. A run of L occurrences of a single weight v after position N gives

    T_N − v/(B−1) = B⁻ᴸ (T_(N+L) − v/(B−1)).

Arbitrarily long runs therefore give an exact visit to v/(B−1). For every weight these visits occur arbitrarily late, by taking long runs arbitrarily late. Starting from a visit to the fixed point zero, the recursion stays in the integer ring forever. Consequently every v/(B−1) belongs to the integer ring. The nonunit B−1 divides every normalized weight, contradicting their greatest common divisor one. For a constant weight v the value is v/(B−1). Shiu provides the late runs of every reduced residue. An independent Lean implementation can start with the bounded-lattice lemma and the two fixed points for the actual binary series. The Gaussian integers with |B| > 1 and |B−1| = 1 are exactly 2, 1+i and 1−i.

For the original binary digits one can include **every** Gaussian integer B with |B| > 1. Two exact visits to zero enclose a finite word whose polynomial in B vanishes. If the word contains a one, divide out every trailing factor B. The remaining polynomial has constant term one, so its value modulo B is one, contradicting its vanishing. Since zero visits are arbitrarily late and ones recur, such a word must exist. This covers the exceptional bases 1+i and 1−i for the original F, and yields the precise target F(1/B) ∉ ℚ(i) at every such lattice point. The integer analogue already gives irrationality at every −1/b with b ≥ 2. This additional argument uses binary coefficients. For general weights with B−1 a unit the classification remains a separate question.

A stronger consequence at z = i/b concerns the two coordinates separately. For each fixed stride h ≥ 1 and index offset r, the stream d_(hk+r) still has arbitrarily late runs of zeros and of ones of every length. An interval of hL consecutive original indices contains L consecutive indices of each chosen congruence class. The negative-base binary argument therefore applies to each such stream. Index d₁, d₂, … by the exponent of z, so d₁ belongs to the prime three and equals `Real.rokickiDigit 0`. For integer b ≥ 2 the real part of F(i/b) reads d₂, d₄, … in base −b². Its imaginary part is −b times the series reading d₁, d₃, … in that base. Both series begin at power (−b²)⁻¹. Hence both coordinates are irrational on paper. No joint equidistribution assumption about even and odd prime indices enters the argument. The discreteness proof for the whole complex value also works in every imaginary quadratic integer ring for binary digits, since a bounded subset of its denominator lattice is finite and every algebraic integer B with |B| > 1 in that ring is a nonunit.

For every nonempty sample E₀,…,Eₙ₋₁, its mean Mₙ and star discrepancy Dₙ each generate ℚ(ρ). Both are irrational and each is transcendental exactly when ρ is. For A > 1/2, the absolute deviation |Mₙ−1/2| and the discrepancy Dₙ each fail the upper bound O(1/(√n (log n)ᴬ)). Lean 4.36 verifies these statements and the exact three-point value D₃ = 2ρ−1. The finite maximum theorem allows ties. The separate argument for uniqueness of the winning signed candidate at every irrational starting point is on paper. [Finite error samples](../RokickiConstant/General/FiniteErrorSample.lean) · [Numerical certificates](error-and-character-experiments.md#what-a-finite-sample-of-normalized-errors-retains)

For each fixed dyadic threshold, the first-order bias in the conjectured distribution of the original normalized errors is H(t) = −T̃(2t)/4, where T̃ is Kobayashi's Gray Takagi function. Its sup norm 2/15 gives a conditional lower limit for the star discrepancy divided by (log log x)/log x, from the fixed-word conjecture alone. The finite coefficient calculation, its continuous extension and the prime-frequency assumption are distinguished in the [derivation](tail-discrepancy.md).

### Independence of the coordinates that reconstruct the primes

Let ρⱼ be the constant formed by bit j of each odd prime, with ρ₀ = 1 and ρ₁ = ρ. Lean 4.36 proves that the entire countable family is linearly independent over ℚ under the prime-run hypothesis for each modulus 2ᵏ with k ≥ 2. Lean 4.33 verifies the unconditional theorem by supplying Shiu at those moduli. [Unconditional coordinate theorems](external/CoordinateIndependence.lean) Given a finite rational relation, choose k larger than every participating bit index. The primes coprime to 2ᵏ are exactly the odd primes in their original order. The relation thus evaluates a single rational weight on the odd residues modulo 2ᵏ. The checked weight classification forces that weight to be constant. Its sum in base two equals that constant, so a zero relation makes it zero. At the residue 1 one reads off the constant coefficient. At 1+2ʲ one then reads off the coefficient of the jth bit, for each j ≥ 1. In particular at most d−1 of the positive-index coordinates can lie in any given number field of degree d. The checked statement is `Real.linearIndependent_primeBitCoordinate`. The degree bound includes a separate proof that the set being counted is finite. [Coordinate independence](../RokickiConstant/General/CoordinateIndependence.lean) [Prime-bit definitions and reconstruction](../RokickiConstant/General/BitCoordinates.lean) · [Weight classification](external/Shiu.lean)

Lean checks the rational independence of the entire family of bit products, including the empty product. The following spanning and dimension statements for rational residue weights at power-of-two moduli are on paper. For each finite set S of positive bit indices, form the real number whose nth prime digit is the product of its bits in S. For the empty set use the all-ones stream. At level 2ᵏ these squarefree Boolean monomials form a basis of the rational functions on the k−1 free bits. Indeed their matrix, with a row for each set of positions equal to one, has entry 1 exactly when S is contained in that row set. Ordering by size gives a triangular matrix with diagonal ones. Evaluation by the prime series is an injective linear map by the weight theorem. Thus the level spaces have dimension 2ᵏ⁻¹, refine by summing the two lifts of each residue, and their union has this countable basis. The products here are taken between digits at the same position. The ordinary real products of the coordinates are a separate algebraic-independence question.

This gives a sufficient criterion for transcendence of the original ρ. If infinitely many distinct higher coordinates belonged to ℚ(ρ), then ℚ(ρ) would have infinite dimension over ℚ. No such membership has been proved. The countable linear independence itself is compatible with all coordinates being algebraic in different fields.

### The size of a coordinate recovers a prime count

For j ≥ 1 set a = π(2ʲ) and L = π(2ʲ⁺¹) − π(2ʲ), where π counts all primes up to its argument, including 2. The first one of ρⱼ occurs at position a in its one-based binary expansion. Indeed, a−1 odd primes are at most 2ʲ, all have bit j equal to zero, and Bertrand's theorem puts the next prime strictly between 2ʲ and 2ʲ⁺¹. For j = 1 the endpoint 2 itself is omitted from the odd-prime stream. All L primes in this interval have bit j equal to one. Dirichlet's theorem supplies both bits again in the tail. Thus

    2^(−a) < ρⱼ < 2^(1−a),       1 − 2^(−L) < 2^(a−1) ρⱼ < 1.

In particular, π(2ʲ) = 1 + floor(−log₂ ρⱼ). The coordinates decrease strictly from ρ₀ = 1. The prime number theorem gives L ∼ 2ʲ/(j log 2), so ρⱼ / 2^(1−π(2ʲ)) tends to 1 and −j log(ρⱼ)/2ʲ tends to 1 for the natural logarithm. These are on-paper results. For j = 4 the first one is position six, from the prime 17, and all five primes 17, 19, 23, 29, 31 contribute ones. Finite checks through j = 16 agree with the first-position formula. The Lean targets are the strict dyadic inequalities, exact floor identity, monotonicity and the two limits. [Coordinate definitions](../RokickiConstant/General/BitCoordinates.lean) · [Prime counting in Lean](../RokickiConstantPNT/DigitDensity.lean)

A further consequence to check concerns the higher prime-bit coordinates at the same cutoff. For fixed B > 0 take a power of two Q comparable with (log X)ᴮ. Koukoulopoulos gives every reduced residue class modulo Q within nearly every window of length H = ⌈Q² X^(1/15+δ)⌉. Its bound for exceptional pairs is O(QX/(log X)ᴬ), so a larger fixed A absorbs Q and restriction to prime starting points. In each good window, all low bit positions 1 through log₂ Q−1 therefore take both values. This suggests simultaneous lower bounds for dyadic approximations to this growing family at the same index. The fixed-coordinate conclusion and uniformity in the bit position are proposed formal targets. [Short-interval input, Theorem 1.3](https://arxiv.org/pdf/1405.6592)

The gap-indicator constant γ has digits equal to the successive gaps of the odd primes modulo four divided by two. It loses one initial bit, which for these primes is known. On paper γ is irrational, and binary normality of γ is equivalent to binary normality of ρ. The converse uses uniform frequencies of long gap blocks and a variance estimate on their two possible residue lifts. Proving that half the gaps change class would settle all four length-two frequencies. [Proof and proposed formal target](transcendence.md#is-normality-visible-in-the-gaps-alone)

### Reassembling the coordinates gives an Erdős prime series

Erdős asked whether S = ∑ₙ≥₁ pₙ/2ⁿ is irrational, where p₁ = 2. This is problem 251 in Bloom's collection. The odd-prime coordinates give an exact expression for this particular number. With rₙ = pₙ₊₁ and ρⱼ the binary stream for bit j of rₙ,

    S = 1 + (1/2) ∑ⱼ≥₀ 2ʲ ρⱼ.

The first term is 2/2. For every odd prime the sum of its bit values times their place weights is exactly rₙ. All terms are nonnegative, so the two sums can be interchanged. Convergence of the prime-weighted sum follows from pₙ = O(n log(n+1)). [Erdős, *On the irrationality of certain series: problems and results*, p. 103](https://renyi.hu/~p_erdos/1988-22.pdf) · [Problem 251](https://www.erdosproblems.com/251)

Let Sₖ keep the initial term 1 and replace each odd prime by its residue in [0,2ᵏ). The finite-coordinate identity gives S₁ = 3/2 and **S₂ = 3/2 + ρ**. At every k ≥ 2, Sₖ is irrational by the classification of nonconstant rational weights on odd residues. The numbers 1, S₂, S₃, … are rationally linearly independent, since Sₖ₊₁−Sₖ = 2ᵏ⁻¹ρₖ and each finite change of basis is triangular with nonzero diagonal. For a hand check, summing the first 401 primes yields approximately 2.200400138, 3.027751807 and 3.416277343 for the first three nonconstant truncations, and 3.674643966 for S. The same 401-term prime sum agrees exactly, as a dyadic rational, with the sum formed by collecting every bit coordinate in that finite sample.

The truncation error by bit position has an on-paper asymptotic S−Sₖ ∼ 2^(k−π(2ᵏ)). Indeed, ρₖ ∼ 2^(1−π(2ᵏ)) by the initial run calculation above. The ratio of successive 2ʲρⱼ tends to zero because π(2ʲ⁺¹)−π(2ʲ) tends to infinity. A positive series whose successive-term ratio tends to zero has tail asymptotic to its first omitted term, here 2ᵏ⁻¹ρₖ. The open arithmetic step is to control rational approximation or carries in the *infinite* weighted sum. The finite-dimensional independence theorem alone does not decide whether S is irrational. Lean 4.36 checks the exact infinite identity, the finite-bit formula, S₂ = 3/2 + ρ, and convergence Sₖ → S. Lean 4.33 also checks the irrationality of every individual Sₖ for k ≥ 2 with the prime-run input discharged. The independence of the family of sections by triangular change of basis and the asymptotic size of the remainder are on paper. [Reassembly theorems](../RokickiConstant/General/ErdosPrimeSeries.lean) · [Unconditional finite-section irrationality](external/ErdosPrimeSeries.lean)
