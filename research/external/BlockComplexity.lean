/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.external.Shiu
import RokickiConstant.General.PrimeBlocks

/-!
# Block complexity of the binary digits of `ρ`, unconditionally

This file is checked on Lean v4.33.0 against the public formal proof
`MaynardBFT.consecutive_primes` of the bounded-span theorem of Banks, Freiberg and
Turnage-Butterbaugh (plby/lean-proofs, `src/latest/Util/MaynardTao/BFT/Result.lean`), through
`RokickiConstant.External.shiuHypothesis` of `research/external/Shiu.lean`. It is not part of the
project's v4.36.0 build.

Here `p(L) = RokickiConstant.primeBlockComplexity L` is the number of distinct words of length
`L` among the binary digits of `ρ`.

## Main statements

* `RokickiConstant.External.primeBlockComplexity_add_two_le`: `p(L) + 2 ≤ p(L + 1)` for `L ≥ 1`.
* `RokickiConstant.External.two_mul_le_primeBlockComplexity`: `2L ≤ p(L)` for `L ≥ 1`.
* `RokickiConstant.External.tendsto_primeBlockComplexity_sub_two_mul`: `p(L) - 2L → ∞`.
-/

open Filter

namespace RokickiConstant.External

/-- **`p(L + 1) ≥ p(L) + 2`** for the binary digits of `ρ` and every `L ≥ 1`. -/
theorem primeBlockComplexity_add_two_le {L : ℕ} (hL : 1 ≤ L) :
    primeBlockComplexity L + 2 ≤ primeBlockComplexity (L + 1) :=
  (shiuHypothesis (by norm_num : 0 < 4)).primeBlockComplexity_add_two_le hL

/-- **`p(L) ≥ 2L`** for the binary digits of `ρ` and every `L ≥ 1`. -/
theorem two_mul_le_primeBlockComplexity {L : ℕ} (hL : 1 ≤ L) :
    2 * L ≤ primeBlockComplexity L :=
  (shiuHypothesis (by norm_num : 0 < 4)).two_mul_le_primeBlockComplexity hL

/-- **`p(L) - 2L → ∞`** for the binary digits of `ρ`. -/
theorem tendsto_primeBlockComplexity_sub_two_mul :
    Tendsto (fun L ↦ (primeBlockComplexity L : ℤ) - 2 * L) atTop atTop :=
  (shiuHypothesis (by norm_num : 0 < 4)).tendsto_primeBlockComplexity_sub_two_mul

end RokickiConstant.External

#print axioms RokickiConstant.External.primeBlockComplexity_add_two_le
#print axioms RokickiConstant.External.two_mul_le_primeBlockComplexity
#print axioms RokickiConstant.External.tendsto_primeBlockComplexity_sub_two_mul
