# Theorem and evidence inventory

Authors: Eric Vergo; Claude (Anthropic).

This file lists what the branch `research/general-character` establishes and how firmly. It
lists the conditional inputs and the open questions. It makes no claim of novelty. Many items
are formal versions of classical facts.

**Check levels**

* **A**: one of the 13 declarations in `research/AuditInherited.lean`. At commit `ed87f4e`,
  built locally with Lean 4.34.1, `#print axioms` reported exactly `propext`,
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

## Research targets

Use zero-based Lean indices for the odd primes, so index zero contributes the digit of 3 with weight 1/2.
The following are targets. A proof appears in the theorem inventory once its hypotheses and axioms have been checked.

* For every n, the last bit of the integer part of 2^(n+1)ρ is the digit of the nth odd prime.
  The strict truncation error after N odd primes is between 0 and 2^(-N).
  Its normalized value is the binary tail and the fractional part of 2^Nρ.
* From the binary coordinates of the ordered odd primes, reconstruct their residues modulo 2^k.
  Coordinate zero is the constant 1, represented by an infinite string of ones.
* The normalized errors have mean 1/2, lower limit 0 and upper limit 1.
  The Nth root of the positive unscaled error tends to 1/2.
  Uniform distribution of the normalized errors is equivalent to binary normality
  and to equidistribution of the consecutive residue words modulo four.
* For b ≥ 2, q ≥ 3 and rational weights on the units modulo q, summing the weights
  at the successive primes coprime to q with coefficients b^(-n), n ≥ 1, gives
  a rational number exactly for constant weights. The relation between 1 and the
  sum of all unit-class indicators generates all rational relations.
  In particular, for the quartic character modulo five with χ(2) = i, the real
  and imaginary parts of its weighted prime sum are linearly independent together with 1.
* The power series of the original digits has radius one and a natural boundary
  on the unit circle, and its value at 1/b recovers the base-b constant.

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

## 3. Literature inputs about the digits (not formalized)

| # | Claim | Level | Source and exact scope |
|---|---|---|---|
| 3.1 | `S(n)` changes sign infinitely often | C | Littlewood 1914 |
| 3.2 | Logarithmic density `≈ 0.9959` of `π(x;4,3) > π(x;4,1)` | C | Rubinstein–Sarnak 1994, **under GRH + LI** |
| 3.3 | For every `q ≥ 3`, every unit class `a` mod `q` and every `L`, some `L` consecutive primes all lie in class `a` | S | D. K. L. Shiu, *Strings of congruent primes*, J. London Math. Soc. 61 (2000), <https://doi.org/10.1112/S0024610799007863>. For `ρ`: `0^L` and `1^L` occur for every `L` |
| 3.3′ | Such strings with bounded gaps | C | Banks–Freiberg–Turnage-Butterbaugh 2015 |
| 3.4 | For fixed length and a prescribed reduced class, strings of consecutive primes all in that class have positive lower proportion | S | J. Maynard, *Dense clusters of primes in subsets*, <https://arxiv.org/abs/1405.2593> |
| 3.5 | Runs starting near index `n` have length `≤ n^{7/12+ε}` | H | follows from a fixed-modulus short-interval estimate: each class mod 4 contains a prime in `[x, x + x^{7/12+ε}]` for large `x`. That estimate is attributed to Huxley-type zero-density results in the inherited notes; no source stating it has been compared |
| 3.6 | Digit `1` has frequency `1/2` | C | PNT in arithmetic progressions |
| 3.7 | Consecutive-prime pattern frequencies `φ(q)^{-r}(1 + c₁(log log x)/log x + …)` and the bias between patterns | conjecture, S | R. J. Lemke Oliver, K. Soundararajan, *Unexpected biases in the distribution of consecutive primes*, <https://arxiv.org/pdf/1603.03720>: Main Conjecture and Conjecture 1.3, derived from Hardy–Littlewood; conditional, not theorems. The finite-range bias is observed (N) |
| 3.8 | Recurrent mixed patterns for squarefree moduli | S | C. F. Lau, *Residue class patterns of consecutive primes*, arXiv:2409.12819 v2, <https://arxiv.org/abs/2409.12819>. For squarefree `q`, any sufficiently long prescribed list of classes contains a shorter ordered pattern of blocks, with block multiplicities bounded by `⌈log m⌉` (`m` as in the abstract), that recurs among consecutive primes. The abstract notes that Shiu with Dirichlet already gives at least `m·φ(q)` recurrent patterns. It does not assert that arbitrary words occur, and `4` is not squarefree, so it does not apply to modulus `4` as stated |

## 4. Elementary consequences recorded in the notes

| # | Statement | Level |
|---|---|---|
| 4.1 | For every `L ≥ 2`, the words `0^{L-1}1`, `10^{L-1}`, `1^{L-1}0`, `01^{L-1}` occur infinitely often in `(b_k)`. This follows from 3.3 and non-periodicity (1.1): every maximal run is finite and borders the other digit. All four length-2 words, and six of the eight length-3 words, are covered; `010` and `101` are not | E (3.3 is not in Mathlib) |
| 4.2 | `010` and `101` occur at least once: `p = 3, 5, 7` give `101`, and `p = 29, 31, 37` give `010` | E (direct computation) |
| 4.3 | Subword complexity `p(n) ≥ n + 1` | E (Morse–Hedlund from 1.1) |
| 4.4 | Dyadic exponent: `|ρ − a/2^m| ≥ 2^{-(m + m^{7/12+ε})}` for large `m` | H (from 3.5; `transcendence.md` §4) |

## 5. Numerical evidence (N; `research/transcendence-evidence.md`)

* PSLQ: no integer polynomial relation of degree `≤ 12` below the reported height bounds.
* Continued fraction: Gauss–Kuzmin, Khinchin and Lévy statistics consistent with a generic
  number.
* `S*(x) < 0` for `99.78%` of integers `x ≤ 15485867`; first `S* > 0` at `x = 26861`, which is
  index `n = 2946` in the scale used by `oscillation.md` and `landau.md`.
* Repeat probability of consecutive digits `≈ 0.437` at `10^6` digits (the LOS bias).

## 6. External formalizations

* Szegő's theorem (a power series with finitely many distinct coefficients is rational or has
  the unit circle as natural boundary) is formalized in Lean in
  `WolframInstitute/Rule30PrizeKit`, revision `fe21c6e1d73fe7cc27072bdd764d0242c99fb727`. No
  licence permitting reuse has been verified. No code is ported from it.

## 7. Open questions

1. Does every `0/1` word occur in `(b_k)`, and does each occur infinitely often? 4.1 covers the
   run-boundary words; for `010` and `101`, occurrence is known (4.2) but infinite recurrence is
   not covered by 3.3, 3.4, 3.8 or 4.1.
2. Does any word of length `≥ 2` have a limiting frequency? Is `ConsecutivePrimesEquidistributed 4`
   true, even for `L = 2`?
3. `Ω₊` and sign changes of `S` within this framework (needs zeros of `L(s, χ)`).
4. Unboundedness of `S` for characters of order `m ≥ 4` without zeros (`higher-order.md`).
5. Irrationality measure: is `μ(ρ) < ∞`? Is `μ(ρ) = 2`?
6. Transcendence of `ρ`: no applicable criterion is known.
7. Even unions with `ν(A) = |A|`, where the parity mechanism is silent (`unions.md`).
