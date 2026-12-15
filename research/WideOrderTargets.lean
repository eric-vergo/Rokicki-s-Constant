/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PowerRateTargets
import research.MixedPowerTargets

/-! # Order restrictions and a two-sided approximation test without reduction -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- Every fixed improvement over exponent one forces a large doubling order.
The presentation need not be reduced, and the numerator is arbitrary. -/
def wideOrderLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ a : ℤ,
    |rokickiConstant - (a : ℝ) / D| ≤ 1 / (D : ℝ) ^ (1 + ε) →
    let q := ordCompl[2] D
    1 < q ∧ ∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD q] →
      log D ^ (1/6 : ℝ) ≤ C * log (log D) ^ (47/6 : ℝ) * P

/-- The same exponent is used for the error and the weight budget.
There is no restriction on the sign of ε − η. -/
def weightedOccurrence : Prop :=
  ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∃ᶠ D : ℕ in atTop, ∃ a : ℤ, a ≠ 0 ∧
    |rokickiConstant - (a : ℝ) / D| ≤ 1 / (D : ℝ) ^ (1 + ε) ∧
    ((ordCompl[2] D : ℕ) : ℝ) ≤ 2 ^ (a.natAbs.factorization 2) * (D : ℝ) ^ (ε - η)

/-- Unbounded occurrence, with fixed positive savings, suffices. -/
def weightedTestLaw : Prop := weightedOccurrence → Transcendental ℚ rokickiConstant

end RokickiConstant.MixedPower
