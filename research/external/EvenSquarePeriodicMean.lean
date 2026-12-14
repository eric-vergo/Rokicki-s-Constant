/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCellTargets
import research.external.EvenSquareFrequency

/-! # Means of periodic predicates on the positive integers -/

open Finset Filter Topology
namespace RokickiConstant.EvenSquares

theorem proportion_nonneg (P : ℕ → Prop) (X : ℕ) : 0 ≤ proportion P X := by
  unfold proportion
  positivity

theorem proportion_le_one (P : ℕ → Prop) (X : ℕ) : proportion P X ≤ 1 := by
  classical
  by_cases h : X = 0
  · simp [proportion, h]
  unfold proportion
  rw [div_le_iff₀ (by positivity), one_mul]
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans (card_range X).le)

theorem proportion_mono {P Q : ℕ → Prop} (h : ∀ i, 0 < i → P i → Q i) (X : ℕ) :
    proportion P X ≤ proportion Q X := by
  classical
  unfold proportion
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine card_le_card fun i hi ↦ ?_
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, h _ (Nat.succ_pos i) (mem_filter.mp hi).2⟩

/-- A complete period gives the limiting proportion. -/
theorem periodic_limit {P : ℕ → Prop} {d : ℕ} (hd : 0 < d)
    (h : ∀ m : ℕ, 0 < m → (P (m + d) ↔ P m)) :
    Tendsto (proportion P) atTop (𝓝 (proportion P d)) := by
  classical
  let S (X : ℕ) := (#{i ∈ range X | P (i + 1)} : ℝ)
  have mono : Monotone S := by
    intro i j hij
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (range_mono hij)))
  have he (b : ℕ) : S (b * d) = b * S d := by
    induction b with
    | zero => simp [S]
    | succ b ih =>
      rw [Nat.succ_mul, add_comm, Nat.cast_succ, add_mul, one_mul, add_comm _ (S d), ← ih]
      unfold S
      rw [← sum_boole, ← sum_boole, ← sum_boole, sum_range_add]
      congr 1
      exact sum_congr rfl fun i _ ↦ by
        simp [show d + i + 1 = i + 1 + d by omega, h _ (Nat.succ_pos i)]
  have hl := (multiple_limit d).mul_const (S d)
  have hu := hl.add (tendsto_const_div_atTop_nhds_zero_nat (S d))
  rw [add_zero] at hu
  change Tendsto (fun X ↦ S X / X) atTop (𝓝 (S d / d))
  rw [div_eq_inv_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · intro X
    dsimp only
    rw [div_mul_eq_mul_div, ← he]
    exact div_le_div_of_nonneg_right (mono (Nat.div_mul_le_self X d)) (by positivity)
  · intro X
    dsimp only
    rw [div_mul_eq_mul_div, ← add_div, ← he]
    have hb := mono (show X ≤ (X / d + 1) * d from (Nat.lt_div_mul_add hd).le.trans_eq
      (Nat.succ_mul _ _).symm)
    rw [he, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← he] at hb
    exact div_le_div_of_nonneg_right hb (by positivity)

end RokickiConstant.EvenSquares
