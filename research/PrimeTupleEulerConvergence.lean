/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleEulerRatio
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # Convergence and positivity of the fixed-tuple singular series -/

open Finset Filter Real
open scoped Topology

namespace RokickiConstant.PrimeTupleSelberg

open PrimeGapDensity

private noncomputable def factor (T : Finset ℕ) (p : ℕ) : ℝ :=
  if p.Prime then singularFactor T p else 1

/-- The Hardy–Littlewood singular series formed from the prime local factors. -/
noncomputable def singularSeries (T : Finset ℕ) : ℝ :=
  ∏' p : ℕ, factor T p

private theorem occupied_eq_card (T : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    occupied T p = (T.image fun a : ℕ ↦ -(a : ZMod p)).card := by
  let : NeZero p := ⟨hp.ne'⟩
  have he : (T.image (· % p)).image (fun a : ℕ ↦ -(a : ZMod p)) =
      T.image (fun a : ℕ ↦ -(a : ZMod p)) := by
    rw [image_image]
    congr 1
    funext a
    simp
  change (T.image (· % p)).card = _
  rw [← he]
  symm
  apply card_image_of_injOn
  intro a ha b hb hab
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  obtain ⟨y, _, rfl⟩ := mem_image.mp hb
  simpa only [ZMod.val_natCast, Nat.mod_mod] using congrArg ZMod.val (neg_inj.mp hab)

private theorem missing_residue_iff (T : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (∃ z : ℕ, ∀ a ∈ T, ¬ p ∣ z + a) ↔ occupied T p < p := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let S := T.image fun a : ℕ ↦ -(a : ZMod p)
  have hcard : (univ : Finset (ZMod p)).card = p := by simp [ZMod.card]
  have hmem (z : ℕ) : (z : ZMod p) ∉ S ↔ ∀ a ∈ T, ¬ p ∣ z + a := by
    simp only [S, mem_image, not_exists, not_and]
    apply forall_congr'
    intro a
    apply imp_congr_right
    intro _
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← eq_neg_iff_add_eq_zero, eq_comm]
  rw [occupied_eq_card T hp.pos]
  change _ ↔ S.card < p
  constructor
  · rintro ⟨z, hz⟩
    calc
      S.card < (univ : Finset (ZMod p)).card := card_lt_card
        (ssubset_iff_subset_not_subset.mpr ⟨subset_univ _, fun h ↦
          (hmem z).mpr hz (h (mem_univ _))⟩)
      _ = p := hcard
  · intro h
    have h' : S.card < (univ : Finset (ZMod p)).card := by simpa only [hcard] using h
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card h'
    exact ⟨z.val, (hmem z.val).mp (by simpa only [ZMod.natCast_zmod_val] using hz)⟩

private theorem factor_nonneg (T : Finset ℕ) (p : ℕ) : 0 ≤ factor T p := by
  classical
  by_cases hp : p.Prime
  · rw [factor, ite_eq_left hp, singularFactor]
    let : NeZero p := ⟨hp.ne_zero⟩
    have hν : (occupied T p : ℝ) ≤ p := by
      rw [occupied_eq_card T hp.pos]
      have h : (T.image fun a : ℕ ↦ -(a : ZMod p)).card ≤ Fintype.card (ZMod p) :=
        card_le_univ _
      rw [ZMod.card] at h
      exact_mod_cast h
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hν))
      (pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp₁)) _)
  · simp [factor, hp]

private theorem factor_pos_iff {T : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    0 < factor T p ↔ occupied T p < p := by
  rw [factor, ite_eq_left hp, singularFactor]
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [div_pos_iff_of_pos_right (pow_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp₁)) _),
    sub_pos, div_lt_one (by positivity)]
  exact_mod_cast Iff.rfl

/-- The constant and linear terms of the binomial cancel, leaving a quadratic error. -/
private theorem binomial_remainder (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    |(1 - x) ^ k - (1 - (k : ℝ) * x)| ≤ (k : ℝ) ^ 2 * x ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (1 - x) ^ (k + 1) - (1 - ((k + 1 : ℕ) : ℝ) * x) =
        (1 - x) * ((1 - x) ^ k - (1 - (k : ℝ) * x)) + (k : ℝ) * x ^ 2 := by
      rw [pow_succ]
      push_cast
      ring
    rw [he]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx₁),
      abs_of_nonneg (show 0 ≤ (k : ℝ) * x ^ 2 by positivity)]
    calc
      _ ≤ (1 - x) * ((k : ℝ) ^ 2 * x ^ 2) + (k : ℝ) * x ^ 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx₁)) _
      _ ≤ _ := by
        push_cast
        nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) ^ 2 * x ^ 2 by positivity) hx,
          mul_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity) (sq_nonneg x)]

private theorem factor_sub_one_le (T : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hT : ∀ a ∈ T, a < p) :
    |factor T p - 1| ≤ ((T.card : ℝ) ^ 2 / (1 / 2 : ℝ) ^ T.card) * ((p : ℝ) ^ 2)⁻¹ := by
  have hcard : occupied T p = T.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    simpa [Nat.mod_eq_of_lt (hT a ha), Nat.mod_eq_of_lt (hT b hb)] using he
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hhalf : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp₂
  have hden : (0 : ℝ) < (1 - (p : ℝ)⁻¹) ^ T.card := pow_pos (by linarith) _
  have hlow : (1 / 2 : ℝ) ^ T.card ≤ (1 - (p : ℝ)⁻¹) ^ T.card :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  rw [factor, ite_eq_left hp, singularFactor, hcard, div_eq_mul_inv (T.card : ℝ),
    div_sub_one hden.ne', abs_div, abs_of_pos hden, abs_sub_comm]
  calc
    _ ≤ ((T.card : ℝ) ^ 2 * ((p : ℝ)⁻¹) ^ 2) / (1 - (p : ℝ)⁻¹) ^ T.card :=
      div_le_div_of_nonneg_right (binomial_remainder _ hx (by linarith)) hden.le
    _ = ((T.card : ℝ) ^ 2 / (1 - (p : ℝ)⁻¹) ^ T.card) * ((p : ℝ)⁻¹) ^ 2 := by ring
    _ ≤ _ := by
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hlow) (by positivity)

private theorem summable_factor_sub_one (T : Finset ℕ) :
    Summable (fun p : ℕ ↦ factor T p - 1) := by
  let C := (T.card : ℝ) ^ 2 / (1 / 2 : ℝ) ^ T.card
  have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  apply (hs.mul_left C).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (T.sup id)] with p h
  change ‖factor T p - 1‖ ≤ C * ((p : ℝ) ^ 2)⁻¹
  by_cases hp : p.Prime
  · rw [Real.norm_eq_abs]
    exact factor_sub_one_le T hp (fun a ha ↦ (Finset.le_sup (f := id) ha).trans_lt h)
  · simpa [factor, hp] using (show 0 ≤ C * ((p : ℝ) ^ 2)⁻¹ by dsimp [C]; positivity)

private theorem multipliable_factor (T : Finset ℕ) : Multipliable (factor T) := by
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable (summable_factor_sub_one T)

/-- The ordinary strict prime-cutoff products converge for every finite tuple. -/
theorem tendsto_singularPartial (T : Finset ℕ) :
    Tendsto (singularPartial T) atTop (𝓝 (singularSeries T)) := by
  apply (multipliable_factor T).hasProd.tendsto_prod_nat.congr
  intro L
  exact (prod_filter _ _).symm

/-- The singular series is nonnegative, including when the tuple has a local obstruction. -/
theorem singularSeries_nonneg (T : Finset ℕ) : 0 ≤ singularSeries T :=
  ge_of_tendsto' (tendsto_singularPartial T) fun L ↦
    prod_nonneg fun p hp ↦ by simpa only [factor, ite_eq_left (mem_filter.mp hp).2] using factor_nonneg T p

/-- Admissibility is equivalent to strict positivity of the convergent singular series. -/
theorem singularSeries_pos_iff (T : Finset ℕ) : 0 < singularSeries T ↔ Admissible T := by
  constructor
  · intro hs p hp
    apply (missing_residue_iff T hp).mpr
    by_contra! h
    have hz : factor T p = 0 :=
      le_antisymm (not_lt.mp (mt (factor_pos_iff hp).mp (not_lt.mpr h))) (factor_nonneg T p)
    exact hs.ne' (tprod_of_exists_eq_zero ⟨p, hz⟩)
  · intro had
    have hp (p : ℕ) : 0 < factor T p := by
      by_cases h : p.Prime
      · exact (factor_pos_iff h).mpr ((missing_residue_iff T h).mp (had p h))
      · simp [factor, h]
    have hlog : Summable (fun p : ℕ ↦ Real.log (factor T p)) := by
      simpa only [add_sub_cancel] using
        Real.summable_log_one_add_of_summable (summable_factor_sub_one T)
    rw [singularSeries, (Real.hasProd_of_hasSum_log hp hlog.hasSum).tprod_eq]
    positivity

theorem singularSeries_eq_zero_iff (T : Finset ℕ) : singularSeries T = 0 ↔ ¬ Admissible T := by
  rw [← singularSeries_pos_iff, not_lt]
  exact ⟨fun h ↦ h.le, fun h ↦ h.antisymm (singularSeries_nonneg T)⟩

end RokickiConstant.PrimeTupleSelberg

#print axioms RokickiConstant.PrimeTupleSelberg.tendsto_singularPartial
#print axioms RokickiConstant.PrimeTupleSelberg.singularSeries_pos_iff
