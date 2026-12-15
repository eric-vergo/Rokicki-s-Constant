/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandLocalTargets

/-! # From one residue to a band of independent prime coordinates -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

def bandSlotsLaw : Prop :=
  ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) → ∀ L m : ℕ, ∀ σ : Fin 4 → Fin m, ∀ a : Fin m → ℕ,
    unitMean B L σ a = ∑ t ∈ retained B L, ∏ p : ↥B, slotMean p.val σ a (t p)

end RokickiConstant.MarkedMoments.Lag.Band
