/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.WeightedResidualTargets

/-! # Direct residual hits and the necessity of large order after reduction -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- For the order inference from a residual alone the displayed presentation is reduced. -/
def reducedResidualOrderLaw : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
    ∀ a : ℤ, 1 ≤ a → a ≤ D → D.Coprime a.natAbs →
    weightedResidual rokickiConstant D a ≤ 1 / (D:ℝ)^η →
    let q := ordCompl[2] D
    1 < q ∧ ∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD q] →
      log D ^ (1/6 : ℝ) ≤ C * log (log D) ^ (47/6 : ℝ) * P

/-- At exponent one in the residual, quadratic precision need not buy any
power saving from the two-parts. A single finite hit proves no recurrence. -/
def fiveSeventhsLaw : Prop :=
  rokickiConstant ∈ Set.Icc (179/256 : ℝ) (180/256) ∧
  |rokickiConstant - 5/7| < 1/7^2 ∧
  1/2 < weightedResidual rokickiConstant 7 5 ∧ weightedResidual rokickiConstant 7 5 < 1 ∧
  (∀ η : ℝ, 0 < η → 2^((5:ℕ).factorization 2) * (7:ℝ)^(1-η) <
    ((ordCompl[2] 7 : ℕ) : ℝ))

end RokickiConstant.MixedPower
