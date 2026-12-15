/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeNearPowerValuationTargets

/-! # A near-power multiple of the denominator -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower

/-- Exclude an exact power and any large binary part of the product,
for every integer numerator at quadratic accuracy. -/
def excluded (ε : ℝ) (J b D : ℕ) : Prop :=
  ∀ a : ℤ, |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2 →
    b*D ≠ 2^J ∧ a ≠ 0 ∧ (2:ℝ)^((a.natAbs*D).factorization 2) < (D:ℝ)^ε

/-- The multiplier can exceed the denominator by a small power. -/
def multiplierLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ b D : ℕ, 0 < b → 0 < D →
    let δ := min (1/16) (ε/32)
    (b:ℝ) ≤ (D:ℝ)^((1:ℝ)+δ) → |(b:ℝ)*D - 2^J| ≤ (2:ℝ)^(δ*J) → excluded ε J b D

def smallMultiplierLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ b D : ℕ, 0 < b → b ≤ D →
    |(b:ℝ)*D - 2^J| ≤ (2:ℝ)^(min (1/16) (ε/32)*J) → excluded ε J b D

/-- Either sign and any positive cofactor at most the denominator. -/
def divisorLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ b D : ℕ, 0 < b → b ≤ D →
    b*D+1 = 2^J ∨ b*D = 2^J+1 → excluded ε J b D

/-- These denominators remain a fixed relative distance from the adjacent
powers of two and have full period J under doubling. -/
def thirdsLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, Even J →
    let D := (2^J-1)/3
    3*D+1 = 2^J ∧ 5*2^J ≤ 16*D ∧ 8*D ≤ 3*2^J ∧
      2^J ≡ 1 [MOD D] ∧ (∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD D] → J ≤ P) ∧
      excluded ε J 3 D

end RokickiConstant.MarkedMoments.Lag.NearPower
