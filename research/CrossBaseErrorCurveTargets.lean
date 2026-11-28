/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasTargets
import RokickiConstant.General.GeneratingSeries

/-! # Geometric averages of the normalized truncation errors -/

open Real

namespace RokickiConstant.CrossBase

/-- The error after truncating the actual binary prime expansion at position n. -/
noncomputable abbrev truncationTail (n : ℕ) := binaryTail rokickiDigit n

/-- Geometric average of the errors after the first and subsequent truncations. -/
noncomputable def errorBiasCurve (z : ℂ) : ℂ :=
  (1 - z) * ∑' n, (truncationTail (n + 1) : ℂ) * z ^ n

/-- Power-series coefficients of the error curve, starting with the first truncated tail. -/
noncomputable def errorBiasCoeff : ℕ → ℝ
  | 0 => truncationTail 1
  | n + 1 => truncationTail (n + 2) - truncationTail (n + 1)

/-- The geometric error average is the ordinary generating series of its signed
coefficients on the disk. Its reciprocal-integer samples recover the real bias. -/
def errorBiasCurveLaw : Prop :=
  (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n ↦ (errorBiasCoeff n : ℂ) * z ^ n) (errorBiasCurve z) ∧
    z * (1 - 2 * z) * errorBiasCurve z =
      (1 - z) * (2 * (rokickiConstant : ℂ) * z - digitSeries z)) ∧
  (∀ b : ℕ, 3 ≤ b → errorBiasCurve (b : ℂ)⁻¹ = (distinctFailureBias b : ℂ)) ∧
  (∀ n, errorBiasCoeff (n+1) < 0 ↔ oddPrime (n+1) % 4 = 3)

end RokickiConstant.CrossBase
