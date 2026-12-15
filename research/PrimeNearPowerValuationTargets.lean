/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeNearPowerTargets
import Mathlib.Data.Nat.Factorization.Defs

/-! # Excluding a large binary part of the numerator-denominator product -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower

/-- At rounding precision a trailing zero block can reach only slightly
beyond the unspecified part of the denominator. -/
def trailingLaw : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∀ J D : ℕ, near D J L →
    ∀ a : ℤ, |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ) → ∀ m ≤ L, (2:ℤ)^(J-m) ∣ a →
      (L:ℝ) - m ≤ 5 + C*L*exp (-c * sqrt (log L))

/-- Quadratic accuracy excludes the exact power and controls both binary factors.
The fixed admissible fraction of unspecified bits depends only on ε. -/
def productLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ J : ℕ in atTop, ∀ L D : ℕ,
    near D J L → ((J-L:ℕ):ℝ) ≤ δ*J → ∀ a : ℤ,
      |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2 →
        D ≠ 2^J ∧ a ≠ 0 ∧ (2:ℝ)^((a.natAbs*D).factorization 2) < (D:ℝ)^ε

/-- Neither the sequence of heights nor the denominators need be monotone. -/
def sequenceLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ J L D : ℕ → ℕ, Tendsto J atTop atTop →
    Tendsto (fun i ↦ ((J i-L i:ℕ):ℝ)/(J i:ℝ)) atTop (nhds 0) →
      ∀ᶠ i : ℕ in atTop, near (D i) (J i) (L i) → ∀ a : ℤ,
        |rokickiConstant - a/(D i:ℝ)| ≤ 1/(D i:ℝ)^2 →
          (2:ℝ)^((a.natAbs*D i).factorization 2) < (D i:ℝ)^ε

end RokickiConstant.MarkedMoments.Lag.NearPower
