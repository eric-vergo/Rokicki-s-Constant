/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.MixedStrip

/-! # Local maximum norms and the rational projective height -/

open NumberField Finset Real
namespace RokickiConstant.MixedPower

variable {ι : Type} [Fintype ι] [Nonempty ι]

noncomputable def finiteMax (x : ι → ℤ) (v : FinitePlace ℚ) : ℝ :=
  ⨆ j, v (x j : ℚ)

private theorem finiteMax_bounds (x : ι → ℤ) (v : FinitePlace ℚ) :
    0 ≤ finiteMax x v ∧ finiteMax x v ≤ 1 := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact ⟨Finite.le_ciSup_of_le j (apply_nonneg v _), ciSup_le fun i ↦ finite_int_le_one v _⟩

theorem max_pivot {x : ι → ℤ} {i : ι} (hm : ∀ j, |(x j : ℝ)| ≤ |(x i : ℝ)|) :
    (⨆ j, |(x j : ℝ)|) = |(x i : ℝ)| :=
  le_antisymm (ciSup_le hm) (Finite.le_ciSup_of_le i le_rfl)

private theorem height_bounds {x : ι → ℤ} {i : ι} (hx : ∀ j, x j ≠ 0)
    (hm : ∀ j, |(x j : ℝ)| ≤ |(x i : ℝ)|) (V : Finset (FinitePlace ℚ)) :
    Height.mulHeight (fun j ↦ (x j : ℚ)) ≤ |(x i : ℝ)| * ∏ v ∈ V, finiteMax x v ∧
      |(x i : ℝ)| * ∏ v ∈ V, finiteMax x v ≤ |(x i : ℝ)| := by
  classical
  have hx' (j) : (x j : ℚ) ≠ 0 := by exact_mod_cast hx j
  have h₀ : (fun j ↦ (x j : ℚ)) ≠ 0 := fun h ↦ hx' i (congrFun h i)
  have hf : Function.HasFiniteMulSupport (finiteMax x) :=
    Function.HasFiniteMulSupport.iSup (fun j ↦ FinitePlace.hasFiniteMulSupport (hx' j))
  have hf' : (∏ᶠ v, finiteMax x v) ≤ ∏ v ∈ V, finiteMax x v := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := V ∪ hf.toFinset)
      (fun v hv ↦ mem_union_right _ (hf.mem_toFinset.mpr hv))]
    exact prod_le_prod_of_subset_of_le_one₀ subset_union_left
      (fun v _ ↦ (finiteMax_bounds x v).1) fun v _ _ ↦ (finiteMax_bounds x v).2
  constructor
  · rw [NumberField.mulHeight_eq h₀]
    simpa [Rat.infinitePlace_apply, Int.norm_eq_abs, max_pivot hm, finiteMax] using
      mul_le_mul_of_nonneg_left hf' (abs_nonneg (x i : ℝ))
  · exact mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀
      (fun v _ ↦ (finiteMax_bounds x v).1) fun v _ ↦ (finiteMax_bounds x v).2)

private theorem relative_bound {A H M T η : ℝ} {r : ℕ} (hh : 0 < H) (hht : H ≤ T)
    (htm : T ≤ M) (hη : 0 < η) (ha : A * M ≤ M ^ (1 - η)) :
    A / T^r ≤ H ^ (-(r : ℝ) - η) := by
  have ht := hh.trans_le hht
  have hm := ht.trans_le htm
  have hu : A ≤ (H^η)⁻¹ := by
    rw [rpow_sub hm, rpow_one, le_div_iff₀ (by positivity)] at ha
    refine le_trans ?_ (inv_anti₀ (by positivity) (rpow_le_rpow hh.le (hht.trans htm) hη.le))
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by linarith only [ha]) hm
  refine le_trans (div_le_div₀ (by positivity) hu (by positivity) (pow_le_pow_left₀ hh.le hht _)) ?_
  rw [rpow_sub hh, rpow_neg hh.le, rpow_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_comm]

theorem normalized_product [DecidableEq ι] {x : ι → ℤ} {i : ι} (hx : ∀ j, x j ≠ 0)
    (hm : ∀ j, |(x j : ℝ)| ≤ |(x i : ℝ)|) {V : Finset (FinitePlace ℚ)}
    {S : Finset ℕ} (hv : ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| * ∏ v ∈ V, v (a : ℚ) ≤ outside S a)
    {η A : ℝ} (hη : 0 < η)
    (hu : |A| * (∏ j, (outside S (x j) : ℝ)) ≤ |(x i : ℝ)| ^ (1-η)) :
    (∏ j, (if j = i then |A| else |(x j : ℝ)|) / |(x i : ℝ)|) *
        (∏ v ∈ V, ∏ j, v (x j : ℚ) / finiteMax x v) ≤
      Height.mulHeight (fun j ↦ (x j : ℚ)) ^ (-(Fintype.card ι : ℝ) - η) := by
  classical
  obtain ⟨h₁,h₂⟩ := height_bounds hx hm V
  simp only [prod_div_distrib, prod_const, card_univ, prod_pow]
  rw [div_mul_div_comm, ← mul_pow]
  apply relative_bound (Height.mulHeight_pos _) h₁ h₂ hη
  have he : (∏ j, if j = i then |A| else |(x j : ℝ)|) * |(x i : ℝ)| =
      |A| * ∏ j, |(x j : ℝ)| := by
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j ↦ |(x j : ℝ)|)
      (mem_univ i), ite_eq_left rfl]
    have eq : (∏ j ∈ univ.erase i, if j = i then |A| else |(x j : ℝ)|) =
        ∏ j ∈ univ.erase i, |(x j : ℝ)| :=
      prod_congr rfl fun _ hj ↦ ite_eq_right (mem_erase.mp hj).1
    rw [eq]
    ring
  rw [mul_right_comm, he, mul_assoc, prod_comm (s := V), ← prod_mul_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ fun j _ ↦ hv _ (hx j))
    (abs_nonneg A)) hu
  exact fun j _ ↦ mul_nonneg (abs_nonneg _) (prod_nonneg fun _ _ ↦ apply_nonneg _ _)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.normalized_product
