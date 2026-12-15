/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotDigitTargets

/-! # The field allowed by the Pisot hypothesis -/

open Real
namespace RokickiConstant.Pisot

/-- The hypothesis cannot hold after enlarging the number field. -/
def primitiveLaw (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (ι : K →+* ℝ) (β : K), contracts ι β →
    IntermediateField.adjoin ℚ ({β} : Set K) = ⊤

/-- The golden-ratio reading lies outside the whole quadratic field. -/
def quadraticLaw : Prop :=
  (∑' n, (rokickiDigit n : ℝ) / goldenRatio^(n+1)) ∉
    IntermediateField.adjoin ℚ ({√5} : Set ℝ)

end RokickiConstant.Pisot
