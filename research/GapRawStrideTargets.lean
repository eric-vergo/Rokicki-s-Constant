/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordSpreadTargets

/-! # A critical moment at stride two without a phase tag -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries

/-- Count ordered pairs of starts with equal raw words, retaining self-pairs. -/
noncomputable def rawSquares (L d h : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ w ∈ I.image (signatureWord L d h),
    ((I.filter fun i ↦ signatureWord L d h i = w).card:ℝ)^2

/-- No auxiliary period in the data. Every base strictly below e/2 suffices. -/
def rawStrideInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → c < exp 1/2 →
    ∃ᶠ h : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ L, 2*L ≤ N ∧ ∃ I ⊆ Ico N (2*N-2*h),
      (N:ℝ) - I.card ≤ ε*N ∧
      (c*log N)^(h+1) * rawSquares L 2 h I ≤ (N:ℝ)^2

def rawStrideCriterion : Prop := rawStrideInput → Irrational primeSeries

end RokickiConstant.GapCarry
