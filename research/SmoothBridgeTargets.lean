/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothPackingTargets
import research.WeightedResidualTargets

/-! # Exact relation with the mixed-power and dyadic tests -/

namespace RokickiConstant.MixedPower

/-- Signed numerator, with no reduction or size hypothesis. -/
def smoothProductLaw : Prop :=
  ∀ (S : Finset ℕ) (x : ℝ) (a : ℤ) (D : ℕ), a ≠ 0 → 0 < D →
    |x - a / (D:ℝ)| * ((outside S a : ℝ) * outside S D) =
      (|(a:ℝ)| / D) *
        (|D*x - a| * D / ((smoothPart S a.natAbs : ℝ) * smoothPart S D))

/-- At positive numerator the weighted residual enters with factor a/D. -/
def smoothWeightLaw : Prop :=
  ∀ (S : Finset ℕ) (x : ℝ) (a D : ℕ), 0 < a → 0 < D →
    |x - a / (D:ℝ)| * ((outside S a : ℝ) * outside S D) =
      ((a:ℝ) / D) * smoothResidual S x a D

def dyadicWeightLaw : Prop :=
  ∀ (x : ℝ) (a D : ℕ), smoothResidual {2} x a D = weightedResidual x D a

end RokickiConstant.MixedPower
