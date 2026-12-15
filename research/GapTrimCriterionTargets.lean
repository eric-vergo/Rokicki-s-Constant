/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordSpreadTargets

/-! # Critical weighted collision test after discarding rare starts -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries

/-- At each loss tolerance, choose the base, then arbitrarily large fixed
lengths h+1 and arbitrarily late shells for each such length. -/
def trimmedStrideInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, exp 1/2 < c ∧
    ∃ᶠ h : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ I ⊆ Ico N (2*N-2*h),
      (N:ℝ) - I.card ≤ ε*N ∧
      (c*log N)^(h+1) * rankPeriod N *
        (∑ w ∈ I.image (taggedWord N 2 h),
          ((I.filter fun i ↦ taggedWord N 2 h i = w).card:ℝ)^2) ≤ (N:ℝ)^2

def trimmedStrideCriterion : Prop := trimmedStrideInput → Irrational primeSeries

end RokickiConstant.GapCarry
