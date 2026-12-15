/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankTargets

/-! # Ceiling from the even residues of a past packet -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

/-- Either the increasing or decreasing order suffices for this upper bound. -/
def rankCeiling : Prop :=
  ∀ N L t : ℕ, 0 < L → L < N → ∃ f, signatureCode N L t f ∧
    2 * (∑ i ∈ Ico N (2*N), f i) ≤ N * (2^(L-1)-1)

/-- An explicit logarithmic upper bound complements every exponent below one. -/
def shortRankUpper : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ f, shortCode N f ∧
    (∑ i ∈ Ico N (2*N), (f i : ℝ)) ≤ N * log N / log 2

end RokickiConstant.GapCarry
