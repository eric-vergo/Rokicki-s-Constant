/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErdosPrimeSeries

/-! # First irrational finite sections of the prime-power series -/

namespace RokickiConstant.ErdosPrimeSeries

/-- Keep the leading numerator `2 ^ t` intact and retain the lowest `k` bits of each
subsequent prime power. -/
noncomputable def powerSection (t k : ℕ) : ℝ :=
  2 ^ t / 2 + (∑' n : ℕ, ((oddPrime n ^ t % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1)) / 2

/-- For an even exponent factored as `2^(e+1) * u` with odd `u`, the first
variable residue has two possible values, distinguished modulo eight. -/
def EvenPowerThreshold : Prop := ∀ e u r : ℕ, Odd u → Odd r →
  r ^ (2 ^ (e + 1) * u) % 2 ^ (e + 4) =
    1 + (if r % 8 = 3 ∨ r % 8 = 5 then 1 else 0) * 2 ^ (e + 3)

/-- For odd exponents the threshold is two bits; for even exponents it is
three more than the exponent of two in their factorization. -/
def PowerSectionIrrationality : Prop :=
  (∀ t k : ℕ, Odd t → (Irrational (powerSection t k) ↔ 2 ≤ k)) ∧
  (∀ e u k : ℕ, Odd u → (Irrational (powerSection (2 ^ (e + 1) * u) k) ↔ e + 4 ≤ k))

end RokickiConstant.ErdosPrimeSeries
