/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedPowerTargets

/-! # A weighted four-word test for dense and sparse prime readings -/

open Real Filter Finset
namespace RokickiConstant.MixedPower

/-- The integer represented by the first n prime digits in base b. -/
noncomputable def primePrefix (b n : ℕ) : ℤ :=
  ∑ i ∈ range n, (rokickiDigit i : ℤ) * b ^ (n-1-i)

/-- The signed integer in fact lies in the base-b word interval. -/
noncomputable def carryWord (b L u : ℕ) : ℤ :=
  primePrefix b (u+L) - (b:ℤ)^L * primePrefix b u

/-- The last start tends to infinity. The length covers a fixed proportion
of that start. Distinct ordered starts prevent a zero signed multiplier. -/
def carryHits (b : ℕ) : Prop :=
  ∃ C : ℕ, ∃ᶠ z : ℕ in atTop, ∃ u v w L : ℕ,
    u < v ∧ v < w ∧ w < z ∧ z ≤ C*L ∧
    |3 * carryWord b L z + carryWord b L w -
      2 * (carryWord b L u + carryWord b L v)| ≤ (b:ℤ)^(L/4)

/-- Every integer radix admits the same reduction, with its own fixed prime support. -/
def carryApproximationLaw : Prop :=
  ∀ b : ℕ, 2 ≤ b → carryHits b → mixedApproximation (rokickiConstantBase b)

/-- The binary test is direct. For base four the implication for the
original value uses a separate rational affine relation. -/
def carryTestLaw : Prop :=
  (carryHits 2 → Transcendental ℚ rokickiConstant) ∧
  (carryHits 4 → Transcendental ℚ (rokickiConstantBase 4)) ∧
  (carryHits 4 → ∀ r s : ℚ, rokickiConstantBase 4 = r + s * rokickiConstant →
    Transcendental ℚ rokickiConstant)

end RokickiConstant.MixedPower
