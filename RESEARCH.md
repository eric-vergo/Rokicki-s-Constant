# Research fork: coverage map

This branch (`research/general-character`) extends the development on `main` without changing
its statements. New Lean code lives under `RokickiConstant/General/`, and the notes live under
`research/`. This file maps the approved research topics to what the branch covers.

## Status labels

* **Checked.** One of the 13 declarations listed in `research/AuditInherited.lean`. At commit
  `ed87f4e`, built locally with Lean 4.34.1, `#print axioms` reported exactly `propext`,
  `Classical.choice` and `Quot.sound` for each of them.
* **Inherited.** Lean declarations, scripts and notes present at `ed87f4e` from earlier rounds.
  The project records the Lean declarations as sorry-free. Only the 13 checked names had their
  axioms printed. Literature statements in the notes carry their own source status
  (`research/verified-program.md`).
* **Forthcoming.** Approved work that is not yet in commit `ed87f4e`.

## The 13 checked declarations

| Declaration | File | Content |
|---|---|---|
| `rho_irrational` | `Comparator/Solution.lean` | Rokicki's constant is irrational |
| `Real.irrational_rokickiConstantBase` | `General/Irrational.lean` | the same digits read in any base `b ≥ 2` |
| `DirichletCharacter.IsQuadratic.not_exists_norm_sum_le` | `General/CharacterSums.lean` | `Σ_{k<n} χ(p_k)` is unbounded, quadratic nonprincipal `χ` |
| `DirichletCharacter.IsQuadratic.not_exists_norm_sum_sub_mul_le` | `General/CharacterSums.lean` | that sum is not `c·n + O(1)` with `c ≠ 0` |
| `DirichletCharacter.IsQuadratic.irrational_tsum` | `General/Irrational.lean` | `Σ f(χ(p_k))/b^{k+1}` is irrational for an encoding with `f(1) ≠ f(-1)` |
| `Real.irrational_legendreConstant` | `General/Irrational.lean` | Legendre-symbol constants are irrational |
| `DirichletCharacter.irrational_tsum_of_pow_three` | `General/HigherOrder.lean` | cubic-character digit constants are irrational |
| `DirichletCharacter.not_isBigO_rpow_one_third_sub_of_pow_three` | `General/HigherOrder.lean` | order 3: the sum is not `O(n^{1/3-ε})` |
| `Real.irrational_classConstant` | `General/SingleClass.lean` | the digit `[p_k ≡ a (mod q)]`, `q ≥ 3`, gives an irrational constant |
| `Real.irrational_unionConstant_of_odd` | `General/Unions.lean` | the same for a union of an odd number of unit classes |
| `Real.irrational_unionConstant_of_chowla` | `General/Unions.lean` | even unions with `ν(A) ≠ |A|`, assuming `ChowlaHypothesis q` |
| `Real.isNormal_rokickiConstant_of_consecutivePrimesEquidistributed` | `General/Normal.lean` | `ρ` is normal in base 2 if consecutive-prime residue patterns mod 4 are equidistributed |
| `exists_abs_tsum_sub_div_le_of_periodic` | `General/Diophantine.lean` | a periodic stretch of digits gives a rational approximation |

Conditional statements are checked as implications. The two hypotheses (`ChowlaHypothesis`,
`ConsecutivePrimesEquidistributed 4`) are open.

## Coverage by topic

| Topic | Inherited coverage | Checked | Forthcoming |
|---|---|---|---|
| Core theorem | `General/EulerProduct.lean`, `General/CharacterSums.lean`: for quadratic nonprincipal `χ` the prime sum is neither bounded nor linear. `General/HigherOrder.lean`: linear case for every nonprincipal `χ`, unboundedness for order 3 | `rho_irrational`, both `IsQuadratic` sum theorems | — |
| Decoding | `Real.rokickiDigit` (`Defs.lean`); `Real.irrational_residueConstant` (digits recording `p_k mod q`); `scripts/rho.py` (the integers of OEIS A362583 and certified decimal enclosures of `ρ`) | — | approved, not yet present |
| Bit coordinates | `binaryTail` and its recursion (`BinaryExpansion.lean`); base-`b` expansions (`General/Expansion.lean`); digit constants for classes, unions, Beatty, squarefree and two-squares sequences | base-`b`, quadratic, Legendre, cubic, single-class, odd-union and Chowla-conditional constants | approved, not yet present |
| Tails and error limits | `binaryTail_mem_Icc`; `one_div_two_pow_le_abs_tsum_sub_div_two_pow` and the `BreuschFour`-conditional dyadic bound (`General/Diophantine.lean`); enclosures in `scripts/rho.py`; `research/diophantine.md` | `exists_abs_tsum_sub_div_le_of_periodic` | approved, not yet present |
| Weighted sums | summation by parts and the Abel series (`PartialSums.lean`); polynomial and log-power rates (`General/Oscillation.lean`, `General/SingleClassRate.lean`) | order-3 rate | approved, not yet present |
| Quartic | `research/higher-order.md`: for order `m ≥ 4` unboundedness is not proved by this method; a conditional theorem for squarefree `m`; the cancellation for `m = 4`. The linear case covers quartic `χ` | — | approved, not yet present |
| Generating series | the Euler product and Abel series (`General/EulerProduct.lean`, `PartialSums.lean`); the natural boundary of `Σ b_k z^{k-1}` (cited, `research/transcendence.md` §2) | — | approved, not yet present |
| Normality | `General/Normal.lean`; `research/transcendence.md` §1, §5 | the conditional normality theorem | approved, not yet present |
| Biases | one-sided Chebyshev bias `Ω₋` via Landau's theorem (`General/Landau.lean`, `research/landau.md`); `research/oscillation.md`; finite-range statistics (`research/transcendence-evidence.md`) | — | approved, not yet present; `scripts/consecutive_primes.py` and `tests/test_cli.py` are in the working tree, outside `ed87f4e` |
| Transcendence | `research/transcendence.md`; Liouville variant at factorial positions (`General/Lacunary.lean`) | — | approved, not yet present |

An external Lean formalization of Szegő's theorem (a power series with finitely many distinct
coefficients is rational or has the unit circle as natural boundary) exists in
`WolframInstitute/Rule30PrizeKit` at revision `fe21c6e1d73fe7cc27072bdd764d0242c99fb727`. No
licence permitting reuse has been verified, so no code is ported from it.

## Notes

| File | Contents |
|---|---|
| `research/verified-program.md` | inventory of theorems, conditional inputs and literature claims, with source and axiom status |
| `research/transcendence.md` | transcendence criteria, what is known about the digit sequence, dyadic approximation |
| `research/transcendence-evidence.md` | computational evidence, reproduced by `scripts/transcendence_evidence.py` |
| `research/PROGRAM.md` | the earlier rounds and their outcomes |
| `research/higher-order.md`, `oscillation.md`, `landau.md`, `diophantine.md`, `sequences.md` | the four directions and the Landau round |
| `research/single-class.md`, `single-class-rate.md`, `unions.md` | single classes, rates, unions |
| `research/beatty.md`, `two-squares-squarefree.md`, `gaussian-primes.md`, `elliptic.md` | other sequences |
| `research/AuditInherited.lean` | the 13 `#print axioms` checks |
