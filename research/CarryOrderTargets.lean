/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.CarryBlockTargets
import research.PowerGridTargets

/-! # The modular obstruction with an optional affine transfer -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- The signed multiplier before clearing an affine relation. -/
def carryDelta (b u v w z : ℕ) := 3*b^z + b^w - 2*(b^u + b^v)

/-- One weighted collision, direct at b = 2 or transferred from another radix.
The normalisation M > 0 allows either sign of B. -/
def affineHit (b u v w z L M : ℕ) (A B : ℤ) : Prop :=
  2 ≤ b ∧ u < v ∧ v < w ∧ w < z ∧ 0 < M ∧ B ≠ 0 ∧
  B * rokickiConstantBase b = A + M * rokickiConstant ∧
  |3 * carryWord b L z + carryWord b L w -
    2 * (carryWord b L u + carryWord b L v)| ≤ (b:ℤ)^(L/4)

/-- Distance to the nearest integer after clearing denominators. -/
def affineResidualLaw : Prop :=
  ∀ b u v w z L M A B, 4 ≤ L → affineHit b u v w z L M A B →
    0 < M * carryDelta b u v w z ∧
    ∃ a : ℤ, |↑(M * carryDelta b u v w z) * rokickiConstant - a| ≤
      |(B:ℝ)| / (b:ℝ)^(L/4)

/-- The order of the odd part of the cleared multiplier must be large.
All affine data may vary subject to the displayed restrictions. -/
def affineOrderLaw : Prop :=
  ∀ C : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℕ in atTop,
    ∀ b u v w z M A B, affineHit b u v w z L M A B →
    |(B:ℝ)| ≤ 2^(L/16) →
    ∀ s q P : ℕ, s ≤ C*L → 0 < q → 0 < P → 2^P ≡ 1 [MOD q] →
    M * carryDelta b u v w z = q * 2^s →
    let p := (oddPrime (s+L/16) : ℝ)
    p ^ (1/6 : ℝ) ≤ K * log p ^ 8 * P

end RokickiConstant.MixedPower
