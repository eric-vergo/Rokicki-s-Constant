/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ScalarHeightTargets

/-! # Product-formula obstruction for scalar approximations to zero -/

open NumberField Real Finset

namespace RokickiConstant

variable {K : Type*} [Field K] [NumberField K]

/-- Inversion preserves height. Every small archimedean image contributes
at least its local multiplicity times the stated precision to the inverse height. -/
theorem scalarPrecisionLaw_proof (K : Type*) [Field K] [NumberField K] :
    scalarPrecisionLaw K := by
  intro x S Q hx h
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold placeWeight heightBits
  rw [div_mul_eq_mul_div, mul_comm (Module.finrank ℚ K : ℝ), ← div_div,
    div_le_div_iff_of_pos_right hd, le_div_iff₀ hl, ← Height.logHeight₁_inv,
    NumberField.logHeight₁_eq, Finset.sum_mul, Finset.sum_mul]
  refine le_trans ?_ (le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun v _ _ ↦ mul_nonneg (Nat.cast_nonneg v.mult) posLog_nonneg)
  refine Finset.sum_le_sum fun v hv ↦ ?_
  rw [mul_assoc, posLog_apply]
  refine mul_le_mul_of_nonneg_left (le_max_of_le_right ?_) (Nat.cast_nonneg _)
  have hlog := log_le_log (InfinitePlace.pos_iff.mpr hx) (h v hv)
  rw [log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  rw [← v.norm_embedding_eq, map_inv₀, norm_inv, v.norm_embedding_eq, log_inv]
  linarith

/-- The archimedean maximum in the size bound dominates the corresponding average. -/
theorem scalarSizeLE.heightBits_le {x : K} {H : ℝ} (h : scalarSizeLE x H) :
    heightBits x ≤ H := by
  obtain ⟨A, hA, hH⟩ := h
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [heightBits, NumberField.logHeight₁_eq, add_div]
  refine le_trans (add_le_add ?_ le_rfl) hH
  have hm : (∑ v : InfinitePlace K, (v.mult : ℝ)) = Module.finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
  apply (div_le_iff₀ (mul_pos hd hl)).mpr
  calc
    _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * (A * log 2) :=
      sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hA v) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hm]; ring

/-- Raising the coefficient to a power increases the available precision budget linearly. -/
theorem placeWeight_mul_le_of_pow {x : K} (hx : x ≠ 0) (n : ℕ)
    {S : Finset (InfinitePlace K)} {Q : ℝ} (hs : smallAtPlaces S Q (x ^ n)) :
    placeWeight S * Q ≤ n * heightBits x := by
  have h := scalarPrecisionLaw_proof K _ _ _ (pow_ne_zero n hx) hs
  rwa [heightBits, Height.logHeight₁_pow, mul_div_assoc] at h

/-- No nonzero scalar meets the archimedean transfer precision inequality for
a strictly positive size budget and a gap strictly between zero and one. -/
theorem scalarPrecision_exclusion {x : K} (hx : x ≠ 0) {H Q g : ℝ}
    {S : Finset (InfinitePlace K)} (hs : smallAtPlaces S Q x) (hsize : scalarSizeLE x H)
    (hH : 0 < H) (hg : 0 < g) (hg' : g < 1) :
    placeWeight S * Q < H / g ^ 4 := by
  refine lt_of_le_of_lt ((scalarPrecisionLaw_proof K _ _ _ hx hs).trans hsize.heightBits_le) ?_
  exact (lt_div_iff₀ (by positivity : 0 < g ^ 4)).mpr
    (mul_lt_of_lt_one_right hH (pow_lt_one₀ hg.le hg' (by decide)))

end RokickiConstant

#print axioms RokickiConstant.scalarPrecisionLaw_proof
#print axioms RokickiConstant.placeWeight_mul_le_of_pow
#print axioms RokickiConstant.scalarPrecision_exclusion
