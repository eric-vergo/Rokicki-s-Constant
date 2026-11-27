/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CommonModulusTransfer

/-! # Joint classification of rational readings at different prime moduli -/

namespace RokickiConstant

open Finset

variable {ι : Type*} [Fintype ι] {Q b : ℕ} [NeZero Q]
variable {q : ι → ℕ} [∀ i, NeZero (q i)]

/-- The coefficient on each common unit combines the native rational weights with the exact
base shifts caused by lost primes. -/
def commonPrimeWeight (hq : ∀ i, q i ∣ Q) (b : ℕ)
    (c : ι → ℚ) (w : ∀ i, (ZMod (q i))ˣ → ℚ) (u : (ZMod Q)ˣ) : ℚ :=
  ∑ i, c i * (1 / (b : ℚ) ^ exceptionalPrimeCount (q i) Q) * w i (ZMod.unitsMap (hq i) u)

/-- The rational correction collecting the finite prefix discrepancies from each modulus. -/
noncomputable def commonPrimeCorrection (hq : ∀ i, q i ∣ Q) (b : ℕ)
    (c : ι → ℚ) (w : ∀ i, (ZMod (q i))ˣ → ℚ) : ℚ :=
  ∑ i, c i * (nativePrimePrefix (q i) b (commonCutCount (q i) Q) (w i) -
    1 / (b : ℚ) ^ exceptionalPrimeCount (q i) Q *
      nativePrimePrefix Q b (commonCutCount Q Q) (w i ∘ ZMod.unitsMap (hq i)))

/-- The joint reading is one common-modulus reading plus a specified rational number. -/
theorem sum_nativePrimeReadings_eq (hq : ∀ i, q i ∣ Q) (hb : 2 ≤ b)
    (c : ι → ℚ) (w : ∀ i, (ZMod (q i))ˣ → ℚ) :
    (∑ i, (c i : ℝ) * Real.weightedResidueConstant (q i) b (w i)) =
      (commonPrimeCorrection hq b c w : ℝ) +
        Real.weightedResidueConstant Q b (commonPrimeWeight hq b c w) := by
  have h (i : ι) := commonModulusTransfer (hq i) hb (w i)
  unfold CommonModulusTransfer at h
  simp_rw [h, mul_add]
  rw [sum_add_distrib]
  congr 1
  · simp [commonPrimeCorrection]
  · simp only [commonPrimeWeight, Real.weightedResidueConstant_eq_sum hb,
      Rat.cast_sum, Rat.cast_mul, mul_sum, sum_mul, Function.comp_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro i _
    ring

/-- A rational combination of native prime readings is rational exactly when its scaled
weight function on the common modulus is constant. -/
theorem ShiuHypothesis.exists_sum_nativePrimeReadings_eq_ratCast_iff (H : ShiuHypothesis Q)
    (hq : ∀ i, q i ∣ Q) (hb : 2 ≤ b) (c : ι → ℚ) (w : ∀ i, (ZMod (q i))ˣ → ℚ) :
    (∃ r : ℚ, (∑ i, (c i : ℝ) * Real.weightedResidueConstant (q i) b (w i)) = (r : ℝ)) ↔
      ∀ u v, commonPrimeWeight hq b c w u = commonPrimeWeight hq b c w v := by
  rw [sum_nativePrimeReadings_eq hq hb, ← H.exists_weightedResidueConstant_eq_ratCast_iff hb]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r - commonPrimeCorrection hq b c w, by push_cast; linarith⟩
  · rintro ⟨r, hr⟩
    exact ⟨commonPrimeCorrection hq b c w + r, by rw [Rat.cast_add, hr]⟩

end RokickiConstant
