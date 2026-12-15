/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCapSlotsTargets

/-! # A single prime in the four-slot unit average -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- Local expectation when a prime occurs only in the slots of I. -/
noncomputable def slotMean {m : ℕ} (p : ℕ) (σ : Fin 4 → Fin m) (a : Fin m → ℕ)
    (I : Slots) : ℝ :=
  (∑ u ∈ Ico 1 p, ∏ i ∈ I, localTerm p (u + a (σ i))) / (p-1:ℝ)

/-- The generic coefficient is normalized in the empty slot.
All others cost a reciprocal prime, including generic coefficients in nonempty slots. -/
def slotLaw : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m : ℕ, ∀ σ : Fin 4 → Fin m, Function.Surjective σ →
    ∃ f : Slots → Label m → ℝ,
      (∀ I a, slotMean p σ a I = ∑ e, f I e * hit p a e) ∧
      f ∅ none = 1 ∧
      (∀ I e, I ≠ ∅ ∨ e ≠ none → |f I e| ≤ 1024/(p:ℝ)) ∧
      ∑ I, f I none = ((p:ℝ)/(p-1))^4 * (1-(m:ℝ)/(p-1))

end RokickiConstant.MarkedMoments.Lag.Band
