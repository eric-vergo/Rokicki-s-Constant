/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothPackingTargets

/-! # A joint two-prime hit in the original reading -/

open Real
namespace RokickiConstant.MixedPower

/-- The reduced pair 8/9 passes at exponent one half only with both weights. -/
def smoothExampleLaw : Prop :=
  primitivePair 8 9 ∧
    smoothResidual {2,3} rokickiConstant 8 9 < 1/(9:ℝ)^(1/2 : ℝ) ∧
    1 < smoothResidual {2} rokickiConstant 8 9 ∧
    1 < smoothResidual {3} rokickiConstant 8 9

end RokickiConstant.MixedPower
