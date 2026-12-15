/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRawStrideTargets

/-! # The unconditional range of the untagged moment -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

def rawTrimLaw : Prop :=
  ∀ d h : ℕ, 0 < d → ∀ s : ℝ, s < (h:ℝ)+1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∃ I ⊆ Ico N (2*N-d*h),
      (N:ℝ) - I.card ≤ ε*N ∧ (log N)^s * rawSquares (rankDepth N) d h I ≤ (N:ℝ)^2

end RokickiConstant.GapCarry
