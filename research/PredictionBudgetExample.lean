/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PredictionBudget

/-! # The first improvement in the actual prime prediction error -/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.PNT.ModulusTargets

/-- The first improvement, to error `ρ - 1/2`, is first achieved modulo twelve. -/
theorem isLeast_modulus_twelve :
    IsLeast {m : ℕ | 0 < m ∧ ∃ G : ℕ → Prop,
      Tendsto (disagreement m G) atTop (𝓝 (rokickiConstant - 1/2))} 12 := by
  have h₀ : rokickiDigit 0 = 1 := by norm_num [rokickiDigit,Nat.nth_prime_one_eq_three]
  have h₁ : rokickiDigit 1 = 0 := by norm_num [rokickiDigit,Nat.nth_prime_two_eq_five]
  have h := isLeast_modulus_of_drop (n := 0) (by change rokickiDigit 0 ≠ rokickiDigit 1; rw [h₀,h₁]; decide)
  have hr := binaryTail_succ rokickiDigit_le_one 0
  rw [h₀,binaryTail_zero,← rokickiConstant] at hr
  have hhalf : binaryTail rokickiDigit 1 ≤ 1/2 := by
    apply le_of_not_gt
    rw [half_lt_binaryTail_iff]
    norm_num [oddPrime,Nat.nth_prime_two_eq_five]
  have he : optimalError 1 = rokickiConstant - 1/2 := by
    rw [optimalError,min_eq_left (by linarith)]
    norm_num at hr ⊢
    linarith
  simpa [he,modulusCost,oddPrime_zero] using h

end RokickiConstant.PNT.ModulusTargets
