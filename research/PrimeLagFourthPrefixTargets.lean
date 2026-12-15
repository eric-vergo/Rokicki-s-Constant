/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagFourthTargets

/-! # Positive lower density at each fixed lag with one absolute constant -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments

/-- Count only starts whose second odd-prime index is also strictly below N. -/
def fixedLagFourthLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d →
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a ≤ 1 →
      c * N ≤ (d : ℝ)^((4:ℝ)/3) *
        (#{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} : ℝ)

end RokickiConstant.MarkedMoments
