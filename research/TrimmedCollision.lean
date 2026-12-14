/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.TrimmedCollisionTargets

/-! # The upper tail over starts is equivalent to a trimmed pair bound -/

open Real Filter Topology Finset

namespace RokickiConstant.GapWords

theorem sum_keptCount (d : ℕ → Bit) (K : ℕ) (S : Finset ℕ) :
    ∑ w : Word K, (keptCount d w S : ℝ) = S.card := by
  classical
  simp only [keptCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  simp

private theorem heavy_le_trimmed {m n T : ℝ} (hn : 0 ≤ n) (hm : n ≤ m) (ht : 0 < T) :
    (if T < m then m else 0) ≤ 2 * (m - n) + 4 * n ^ 2 / T := by
  have h : 0 ≤ 4 * n ^ 2 / T := by positivity
  split
  · rename_i hT
    by_cases hc : 2 * n ≤ m
    · linarith
    have hp : 2 * n ≤ 4 * n ^ 2 / T := by
      rw [le_div_iff₀ ht]
      nlinarith
    linarith
  · linarith

/-- A heavy word either loses a large share of its starts or contributes
many retained pairs. -/
theorem heavyStarts_le_keptPairs (d : ℕ → Bit) (K N : ℕ) {T : ℝ} (ht : 0 < T)
    {S : Finset ℕ} (hs : S ⊆ range N) :
    (heavyStarts d K N T : ℝ) ≤ 2 * (N - (S.card : ℝ)) + 4 * keptPairs d K S / T := by
  have he := sum_by_word d (fun w : Word K ↦ if T < (count d w N : ℝ) then 1 else 0) N
  simp [← sum_filter] at he
  have h := sum_le_sum (s := univ) fun (w : Word K) _ ↦
    heavy_le_trimmed (Nat.cast_nonneg (keptCount d w S))
      (Nat.cast_le.mpr (show keptCount d w S ≤ count d w N from
        card_le_card (filter_subset_filter _ hs))) ht
  have hc : ∑ w : Word K, (count d w N : ℝ) = N := by
    simpa [keptCount, count] using sum_keptCount d K (range N)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hc, sum_keptCount, ← sum_div, ← mul_sum] at h
  simp only [← sum_filter] at h
  exact he.le.trans h

/-- Any retained family with negligible loss and subexponential mean
pair count gives a vanishing exceptional fraction. -/
theorem trimmedDyadic.typical {d : ℕ → Bit} (h : trimmedDyadic d) : typicalDyadic d := by
  obtain ⟨S, hs, hr, hb⟩ := h
  intro c hc
  have ht := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc))
  have hu := (hr.const_mul 2).add (tendsto_const_nhds.div_atTop ht (a := 4))
  rw [mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun j ↦ by positivity) ?_
  filter_upwards [hb _ (half_pos hc)] with j hj
  have he := heavyStarts_le_keptPairs d j (2 ^ j) (exp_pos (c * j)) (hs j)
  push_cast at he
  refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
  rw [add_div, mul_div_assoc]
  apply add_le_add le_rfl
  simp only [Function.comp_apply]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ) ≤ 4)) (exp_pos _).le)
    (by positivity)).trans_eq ?_
  rw [show exp (c * j) = exp (c / 2 * j) * exp (c / 2 * j) by
    rw [← exp_add]; congr 1; ring]
  field_simp

private noncomputable def lightStarts (d : ℕ → Bit) (K N : ℕ) (T : ℝ) : Finset ℕ :=
  (range N).filter fun m ↦ ¬T < (count d (block d K m) N : ℝ)

private theorem lightStarts_pairs (d : ℕ → Bit) (K N : ℕ) {T : ℝ} (ht : 0 ≤ T) :
    keptPairs d K (lightStarts d K N T) ≤ N * T := by
  let S := lightStarts d K N T
  have hs : S ⊆ range N := filter_subset _ _
  have hcard : (S.card : ℝ) ≤ N := by exact_mod_cast (card_le_card hs).trans_eq (card_range _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard ht)
  rw [← sum_keptCount d K S, sum_mul]
  refine sum_le_sum fun w _ ↦ ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hp : 0 < keptCount d w S
  · obtain ⟨m, hm⟩ := card_pos.mp hp
    obtain ⟨hm, hw⟩ := mem_filter.mp hm
    have h := (mem_filter.mp hm).2
    rw [hw] at h
    exact (Nat.cast_le.mpr (show keptCount d w S ≤ count d w N from
      card_le_card (filter_subset_filter _ hs))).trans (le_of_not_gt h)
  · simpa [S, Nat.eq_zero_of_not_pos hp] using ht

/-- Choose diminishing rates sufficiently slowly so that one deletion
works for all rates. -/
theorem typicalDyadic.trimmed {d : ℕ → Bit} (h : typicalDyadic d) : trimmedDyadic d := by
  classical
  let r (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let P (j i : ℕ) := (heavyStarts d j (2 ^ j) (exp (r i * j)) : ℝ) / 2 ^ j ≤ r i
  have hp (i : ℕ) : ∀ᶠ j in atTop, P j i := by
    have hi : 0 < r i := by unfold r; positivity
    exact (h _ hi).eventually (ge_mem_nhds hi)
  let k (j : ℕ) := Nat.findGreatest (P j) j
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun i ↦ ?_
    filter_upwards [hp i, eventually_ge_atTop i] with j hj hi
    exact Nat.le_findGreatest hi hj
  have ht := hr.comp hk
  let S (j : ℕ) := lightStarts d j (2 ^ j) (exp (r (k j) * j))
  refine ⟨S, fun j ↦ filter_subset _ _, ?_, ?_⟩
  · have he (j : ℕ) : (2 : ℝ) ^ j - (S j).card =
        heavyStarts d j (2 ^ j) (exp (r (k j) * j)) := by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast ((card_filter_add_card_filter_not
        (s := range (2 ^ j)) (fun m ↦ exp (r (k j) * j) < (count d (block d j m) (2 ^ j) : ℝ))).trans
        (card_range _)).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact Eventually.of_forall fun j ↦ by rw [he]; positivity
    filter_upwards [hp 0] with j hj
    rw [he]
    exact Nat.findGreatest_spec (P := P j) (Nat.zero_le j) hj
  intro c hc
  filter_upwards [ht.eventually (ge_mem_nhds hc)] with j hj
  have hb := lightStarts_pairs d j (2 ^ j) (exp_pos (r (k j) * j)).le
  push_cast at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _))) (by positivity))

theorem trimmedDyadicLaw_proof (d : ℕ → Bit) : trimmedDyadicLaw d :=
  ⟨⟨trimmedDyadic.typical, typicalDyadic.trimmed⟩, fun h ↦ h.typical.diagonal.normal⟩

/-- Retaining almost all odd-prime starts and controlling their mean
multiplicity at the dyadic lengths suffices for binary normality of ρ. -/
theorem isNormal_rokickiConstant_of_trimmedDyadic
    (h : trimmedDyadic (fun i ↦ (rokickiDigit i : Bit))) : rokickiConstant.IsNormal 2 :=
  isNormal_rokickiConstant_of_typicalDyadic h.typical

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.trimmedDyadicLaw_proof
#print axioms RokickiConstant.GapWords.isNormal_rokickiConstant_of_trimmedDyadic
