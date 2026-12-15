/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DampedRaceTargets

/-! # Products of binary signs detect all word frequencies -/

open Real Finset Filter Topology
namespace RokickiConstant.DampedRace
open GapWords

def sign (b : Bit) : ℝ := if b = 0 then 1 else -1

/-- Product of the signs at the offsets in J. -/
def character (d : ℕ → Bit) (J : Finset ℕ) (m : ℕ) : ℝ :=
  ∏ j ∈ J, sign (d (m+j))

/-- The Walsh coefficient of the empirical distribution of blocks. -/
noncomputable def bias (d : ℕ → Bit) (J : Finset ℕ) (N : ℕ) : ℝ :=
  (∑ m ∈ range N, character d J m) / N

theorem abs_sign (b : Bit) : |sign b| = 1 := by
  unfold sign
  split <;> norm_num

theorem sign_diff (a b : Bit) : sign (b - a) = sign a * sign b := by
  have h : ∀ a b : Bit, a ≠ 0 → b ≠ 0 → a = b := by decide
  have := h a b
  simp only [sign, sub_eq_zero]
  split_ifs <;> norm_num <;> grind

private def extend {L : ℕ} (w : Word L) (j : ℕ) : Bit := if h : j < L then w ⟨j,h⟩ else 0

private theorem expand_indicator (d : ℕ → Bit) {L : ℕ} (w : Word L) (m : ℕ) :
    (if block d L m = w then (1 : ℝ) else 0) * 2^L =
      ∑ J ∈ (range L).powerset, character (extend w) J 0 * character d J m := by
  simp only [character, zero_add, ← prod_mul_distrib, ← prod_add_one]
  split
  · rename_i h
    subst w
    rw [one_mul]
    have he (j) (hj : j ∈ range L) :
        sign (extend (block d L m) j) * sign (d (m+j)) + 1 = 2 := by
      simp only [extend, dite_eq_left (mem_range.mp hj), block, ← sign_diff, sub_self]
      norm_num [sign]
    rw [prod_congr rfl he, prod_const, card_range]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [zero_mul]
    refine (prod_eq_zero (mem_range.mpr i.isLt) ?_).symm
    simp only [extend, dite_eq_left i.isLt, ← sign_diff]
    rw [sign, ite_eq_right (sub_ne_zero.mpr (show d (m+i) ≠ w i from hi))]
    norm_num

private theorem normal_of_bias (d : ℕ → Bit)
    (h : ∀ J : Finset ℕ, J.Nonempty → Tendsto (bias d J) atTop (𝓝 0)) : Normal d := by
  intro L w
  let f J N := character (extend w) J 0 * bias d J N
  have ht (J : Finset ℕ) : Tendsto (f J) atTop (𝓝 (if J = ∅ then (1:ℝ) else 0)) := by
    by_cases hj : J = ∅
    · subst J
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hn
      simp [f, bias, character, hn.ne']
    · simpa [f,hj] using (h J (nonempty_iff_ne_empty.mpr hj)).const_mul
        (character (extend w) J 0)
  have hf := (tendsto_finsetSum (range L).powerset fun J _ ↦ ht J).div_const (2^L)
  simp only [sum_ite_eq', mem_powerset, empty_subset, ite_true] at hf
  apply hf.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  have he : (count d w N : ℝ) * 2^L =
      ∑ J ∈ (range L).powerset, character (extend w) J 0 * ∑ m ∈ range N, character d J m := by
    rw [show (count d w N : ℝ) = ∑ m ∈ range N,
      if block d L m = w then (1:ℝ) else 0 by simp [count], sum_mul]
    simp_rw [expand_indicator]
    rw [sum_comm]
    simp_rw [mul_sum]
  simp only [f,bias,← mul_div_assoc, ← sum_div, ← he]
  field_simp

private theorem character_sum {L : ℕ} {J : Finset ℕ} (hj : J.Nonempty) (hl : J ⊆ range L) :
    ∑ w : Word L, character (extend w) J 0 = 0 := by
  obtain ⟨j,hj⟩ := hj
  let flip (w : Word L) : Word L := fun i ↦ if i.val = j then w i + 1 else w i
  have he (w : Word L) : character (extend (flip w)) J 0 = -character (extend w) J 0 := by
    have h (k : ℕ) (hk : k ∈ J) :
        sign (extend (flip w) (0+k)) =
          (if k = j then (-1:ℝ) else 1) * sign (extend w (0+k)) := by
      have ha (b : Bit) : sign (b+1) = -sign b := by
        have hc : b + 1 = 0 ↔ b ≠ 0 := (by decide : ∀ b : Bit, b + 1 = 0 ↔ b ≠ 0) b
        simp only [sign, hc]
        split_ifs <;> norm_num; grind
      simp only [zero_add, extend, dite_eq_left (mem_range.mp (hl hk)), flip]
      split <;> simp [ha]
    rw [character, prod_congr rfl h, prod_mul_distrib, prod_ite_eq', ite_eq_left hj, neg_one_mul]
    rfl
  have hv := Equiv.sum_comp (show Word L ≃ Word L from
    Function.Involutive.toPerm flip (by
      intro w
      funext i
      simp only [flip]
      split
      · exact (by decide : ∀ b : Bit, b + 1 + 1 = b) _
      · rfl)) (fun w ↦ character (extend w) J 0)
  change ∑ w, character (extend (flip w)) J 0 = _ at hv
  simp_rw [he, sum_neg_distrib] at hv
  linarith

theorem normal_iff_bias (d : ℕ → Bit) :
    Normal d ↔ ∀ J : Finset ℕ, J.Nonempty → Tendsto (bias d J) atTop (𝓝 0) := by
  refine ⟨fun h J hj ↦ ?_, normal_of_bias d⟩
  let L := J.max' hj + 1
  have hl : J ⊆ range L := fun j h ↦ mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ h))
  have ht := tendsto_finsetSum univ fun w _ ↦ (h L w).const_mul (character (extend w) J 0)
  rw [← sum_mul, character_sum hj hl, zero_mul] at ht
  apply ht.congr'
  filter_upwards with N
  have e (w : Word L) : (count d w N : ℝ) = ∑ m ∈ range N,
      if block d L m = w then (1:ℝ) else 0 := by simp [count]
  simp only [bias, e, ← mul_div_assoc, ← sum_div, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  exact prod_congr rfl fun j h ↦ by simp [extend, mem_range.mp (hl h), block]

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.normal_iff_bias
