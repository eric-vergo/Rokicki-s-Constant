/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MixedPowerTargets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Passing from the approximation denominator to the largest coordinate -/

open Filter Finset Real
namespace RokickiConstant.MixedPower

variable {s S : Finset ℕ} {A B : ℕ → ℚ} {x : ℕ → ℤ} {i : ℕ} {ξ ε : ℝ} {D : ℕ}

def witness (ξ ε : ℝ) (S s : Finset ℕ) (A B : ℕ → ℚ) (D : ℕ) (x : ℕ → ℤ) : Prop :=
  ∃ a : ℤ, (∀ j ∈ s, x j ≠ 0) ∧ form s A x = a ∧ form s B x = D ∧
    |ξ - a / (D:ℝ)| * (∏ j ∈ s, (outside S (x j) : ℝ)) ≤ 1 / (D:ℝ)^ε

theorem outside_pos (S : Finset ℕ) (a : ℤ) : 1 ≤ outside S a := by
  apply Nat.succ_le_iff.mpr
  exact prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _

theorem witness.erase (hw : witness ξ ε S s A B D x) (hi : i ∈ s)
    {A' B' : ℕ → ℚ} (ha : form (s.erase i) A' x = form s A x)
    (hb : form (s.erase i) B' x = form s B x) :
    witness ξ ε S (s.erase i) A' B' D x := by
  obtain ⟨a,hx,hu,hv,he⟩ := hw
  refine ⟨a,fun j hj ↦ hx j (mem_erase.mp hj).2,ha.trans hu,hb.trans hv,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) he
  rw [← prod_erase_mul _ _ hi]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast outside_pos S (x i))

private theorem linear_height (hw : witness ξ ε S s A B D x)
    (hm : ∀ j ∈ s, |(x j : ℝ)| ≤ |(x i : ℝ)|) :
    D ≤ (1 + ∑ j ∈ s, |(B j : ℝ)|) * |(x i : ℝ)| := by
  obtain ⟨a,_,_,hb,_⟩ := hw
  calc
    (D:ℝ) = |form s B x| := by rw [hb, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ j ∈ s, |(B j : ℝ) * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, |(B j : ℝ)| * |(x i : ℝ)| := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hm j hj) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul,add_mul,one_mul]; exact le_add_of_nonneg_left (abs_nonneg _)

private theorem bound_transfer {C M η : ℝ} (hc : 0 < C) (hd : 0 < (D:ℝ))
    (hm : 0 ≤ M) (hh : D ≤ C * M) (ht : 0 ≤ 1-η) (hu : C^(1-η) ≤ (D:ℝ)^(ε-η)) :
    (D:ℝ) / (D:ℝ)^ε ≤ M^(1-η) := by
  calc
    _ = (D:ℝ)^(1-η) / (D:ℝ)^(ε-η) := by rw [← rpow_sub hd, sub_sub_sub_cancel_right,
        rpow_sub hd, rpow_one]
    _ ≤ (C*M)^(1-η) / (D:ℝ)^(ε-η) :=
      div_le_div_of_nonneg_right (rpow_le_rpow hd.le hh ht) (by positivity)
    _ ≤ _ := by
      rw [mul_rpow hc.le hm, div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- Discarding coordinates cannot hurt the product estimate. The threshold
is uniform in the surviving integer coordinates, even under cancellation. -/
theorem eventually_subspace_bound (A B : ℕ → ℚ) (S s : Finset ℕ) (ξ : ℝ)
    {ε η : ℝ} (hη : η < ε) (h₁ : η < 1) (M₀ : ℝ) :
    ∀ᶠ D : ℕ in atTop, ∀ (x : ℕ → ℤ) (i : ℕ), witness ξ ε S s A B D x →
      (∀ j ∈ s, |(x j : ℝ)| ≤ |(x i : ℝ)|) → M₀ ≤ |(x i : ℝ)| ∧
      |∑ j ∈ s, (ξ * (B j : ℝ) - A j) * x j| *
        (∏ j ∈ s, (outside S (x j) : ℝ)) ≤ |(x i : ℝ)|^(1-η) := by
  let C := 1 + ∑ j ∈ s, |(B j : ℝ)|
  have hc : 0 < C := by unfold C; positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 0, ht.eventually_ge_atTop (C*M₀),
    ((tendsto_rpow_atTop (sub_pos.mpr hη)).comp ht).eventually_ge_atTop (C^(1-η))]
    with D hd hl hu x i hw hm
  have hh := linear_height hw hm
  refine ⟨le_of_mul_le_mul_left (hl.trans hh) hc, ?_⟩
  refine le_trans ?_ (bound_transfer hc hd (abs_nonneg _) hh (sub_nonneg.mpr h₁.le) hu)
  obtain ⟨a,_,ha,hb,he⟩ := hw
  have heq : (∑ j ∈ s, (ξ * (B j : ℝ) - A j) * x j) = D * (ξ - a / (D:ℝ)) := by
    simp_rw [sub_mul, mul_assoc]
    rw [sum_sub_distrib, ← mul_sum, ← form, ← form, ha, hb]
    field_simp
  rw [heq, abs_mul, abs_of_pos hd, mul_assoc]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he hd.le

end RokickiConstant.MixedPower
