/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordShannonTargets

/-! # An information threshold on unmodded two-gap observations alone -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries

/-- k consecutive nonoverlapping pairs. The observation is 2g+g' with no reduction. -/
noncomputable def pairWord (k i : ℕ) (j : Fin k) := blockNumerator (i+2*j.val) 2

/-- The k observations cost k+1 rank letters. The same endpoint correction
and population are used in the information and its comparison bound. -/
def pairShannonInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ᶠ N : ℕ in atTop,
    ∃ k ≥ K, ∃ I ⊆ Ico N (2*N-2*k), I.Nonempty ∧
      ((k:ℝ)+1)*I.card*(log (N*log N/(2*I.card)) + 1 - ε) ≤ sampleCost I (pairWord k)

def pairShannonCriterion : Prop := pairShannonInput → Irrational primeSeries

end RokickiConstant.GapCarry
