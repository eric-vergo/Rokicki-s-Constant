/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothMetricCover
import research.SmoothMetricSeries

/-! # Dimension bounds for residual hits and large smooth factors -/

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
namespace RokickiConstant.MixedPower

private theorem split_budget {a D : ℕ} (ha : 0 < a) (hu : a ≤ D) (S : Finset ℕ)
    (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((smoothPart S a : ℝ) * smoothPart S D) ^ κ / (D : ℝ) ^ (r + r) ≤
    factorCost S κ r a * factorCost S κ r D := by
  have hd : 0 < D := ha.trans_le hu
  rw [Real.rpow_add (by positivity), Real.mul_rpow (by positivity) (by positivity),
    factorCost, factorCost, div_mul_div_comm]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hu) hr) (by positivity)

private theorem residual_budget {a D : ℕ} (ha : 0 < a) (hu : a ≤ D)
    {S : Finset ℕ} {η x d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (he : smoothResidual S x a D ≤ 1 / (D : ℝ) ^ η) :
    |x - a / (D : ℝ)| ^ d ≤
      factorCost S d (d * (1 + η / 2)) a * factorCost S d (d * (1 + η / 2)) D := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast ha.trans_le hu
  have hs (n : ℕ) : 0 < (smoothPart S n : ℝ) := by
    exact_mod_cast (show 0 < smoothPart S n from Finset.prod_pos fun p _ ↦ Nat.ordProj_pos n p)
  unfold smoothResidual at he
  have he' : |x - a / (D : ℝ)| ≤
      (smoothPart S a : ℝ) * smoothPart S D / (D : ℝ) ^ (2 + η) := by
    rw [sub_div' hD.ne', mul_comm x, abs_div, abs_of_pos hD, Real.rpow_add hD,
      Real.rpow_two]
    have ht := (div_le_div_iff₀ (mul_pos (hs _) (hs _)) (by positivity)).mp he
    field_simp
    simpa [mul_assoc, mul_left_comm, mul_comm] using ht
  refine (Real.rpow_le_rpow (by positivity) he' hd.le).trans ?_
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hD.le,
    show (2 + η) * d = d * (1 + η / 2) + d * (1 + η / 2) by ring]
  exact split_budget ha hu S d (by positivity)

private theorem valuation_budget {a D : ℕ} (ha : 0 < a) (hu : a ≤ D)
    {S : Finset ℕ} {η x d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (he : |x - a / (D : ℝ)| ≤ 1 / (D : ℝ) ^ 2)
    (hv : (D : ℝ) ^ η ≤ (smoothPart S a : ℝ) * smoothPart S D) :
    |x - a / (D : ℝ)| ^ d ≤
      factorCost S 1 (d + η / 2) a * factorCost S 1 (d + η / 2) D := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast ha.trans_le hu
  refine (Real.rpow_le_rpow (by positivity) he hd.le).trans
    (le_trans ?_ (split_budget ha hu S 1 (r := d + η / 2) (by positivity)))
  rw [Real.rpow_one, Real.div_rpow (by positivity) (by positivity), Real.one_rpow,
    ← Real.rpow_two, ← Real.rpow_mul hD.le,
    show d + η / 2 + (d + η / 2) = 2 * d + η by ring, Real.rpow_add hD]
  field_simp
  exact hv

private theorem dimension_bound {b : ℝ} {E : Set ℝ}
    (he : ∀ d : ℝ, 0 < d → b < d → μH[d] E ≠ ⊤) : dimH E ≤ ENNReal.ofReal b := by
  apply dimH_le
  intro d hd
  by_contra! h
  have h0 : 0 < d := ENNReal.coe_pos.mp (bot_le.trans_lt h)
  rw [ENNReal.coe_nnreal_eq] at h
  exact he d (by exact_mod_cast h0)
    (lt_of_not_ge fun h' ↦ h.not_ge (ENNReal.ofReal_le_ofReal h')) hd

theorem smoothMetricLaw_proof : smoothMetricLaw := by
  intro S hS η hη
  constructor
  · apply dimension_bound
    intro d hd hb
    have hr : 1 < d * (1 + η / 2) := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 + η)).mp hb]
    have hk : d < d * (1 + η / 2) := by nlinarith
    refine product_cover _ hd (factorCost_summable S hS hr hk) (factorCost_nonneg _ _ _) ?_
    intro x hx
    change ∃ᶠ _ in atTop, _ at hx
    exact hx.mono fun D ⟨a, ha, hu, he⟩ ↦ ⟨a, residual_budget ha hu hη hd he⟩
  · apply dimension_bound
    intro d hd hb
    have hr : 1 < d + η / 2 := by linarith
    refine product_cover _ hd (factorCost_summable S hS hr hr) (factorCost_nonneg _ _ _) ?_
    intro x hx
    change ∃ᶠ _ in atTop, _ at hx
    exact hx.mono fun D ⟨a, ha, hu, he, hv⟩ ↦ ⟨a, valuation_budget ha hu hη hd he hv⟩

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.smoothMetricLaw_proof
