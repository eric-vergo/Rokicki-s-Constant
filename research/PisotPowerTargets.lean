/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotDigitTargets
import RokickiConstant.General.GeneratingSeries

/-! # Values of the actual digit series at every positive reciprocal power -/

open Real
namespace RokickiConstant.Pisot

/-- Each evaluation is outside the embedded base field. -/
def powerLaw {K : Type*} [Field K] (ι : K →+* ℝ) (β : K) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ x : K, digitSeries (((ι β : ℝ) : ℂ)⁻¹ ^ m) ≠ ι x

/-- The quadratic field is independent of the positive exponent. -/
def goldenPowerLaw : Prop :=
  ∀ m : ℕ, 0 < m → ∀ x ∈ IntermediateField.adjoin ℚ ({√5} : Set ℝ),
    digitSeries ((goldenRatio : ℂ)⁻¹ ^ m) ≠ (x : ℂ)

end RokickiConstant.Pisot
