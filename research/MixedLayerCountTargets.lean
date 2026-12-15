/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedLayerTargets

/-! # Counting without the unknown period -/

open Finset
namespace RokickiConstant.MixedPower

/-- Explicit bounds at remote precision L. The logarithm is an integer
floor, so the parallel bound includes both zero and one point. -/
def layerCountLaw : Prop :=
  ∀ {F : Finset (ℤ × ℤ)} {k L P : ℕ}, L < P^7 → layerEstimate k P F →
    (¬ parallelVectors F → L*F.card^7 < (24*k^2)^7) ∧
    (parallelVectors F → F.card ≤ 1 + 2*k/(Nat.log (6^7) L + 1))

end RokickiConstant.MixedPower
