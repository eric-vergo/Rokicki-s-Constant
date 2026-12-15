/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankWordTargets

/-! # A small-set test for signature words at stride two -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries

/-- No small support of words carries positive mass, on suitable shells.
The phase overhead and the missing right edge are both charged explicitly. -/
def strideInput : Prop :=
  ∃ c : ℝ, exp 1 / 2 < c ∧ c < 1/log 2 ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, ∃ h : ℕ, 2*h ≤ N ∧
      2*(h:ℝ) ≤ ε*N ∧ (rankPeriod N:ℝ) ≤ (2*c/exp 1)^(h+1) ∧
      ∀ I ⊆ Ico N (2*N), (∀ i ∈ I, i+2*h < 2*N) →
        ((I.image (signatureWord (rankDepth N) 2 h)).card:ℝ) ≤ (c*log N)^(h+1) →
          (I.card:ℝ) ≤ ε*N

def strideCriterion : Prop := strideInput → Irrational primeSeries

end RokickiConstant.GapCarry
