/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareWeights
import research.external.EvenSquareContinuity

/-! # A deterministic bound on the displacement of the retained prime indices -/

open Finset Filter Topology
namespace RokickiConstant.EvenSquares

/-- The streams for which every initial weighted divisor sum is at most K. -/
def boundedCharge (K : ℕ) : Set Stream :=
  {ω | ∀ n, ∑ i ∈ range n, charge i ω ≤ K}

open Classical in
theorem deleted_le {ω : Stream} {K : ℕ} (h : ω ∈ boundedCharge K) (n : ℕ) :
    ((#{i ∈ range n | ¬ keep ω i} : ℕ) : ℝ) ≤ K * Real.sqrt n := by
  classical
  rw [← sum_boole]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h n) (Real.sqrt_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  split
  · rename_i hd
    have he : ω (i + 1) = 0 := by by_contra hne; exact hd (Or.inl hne)
    rw [charge, if_pos he, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show i + 1 ≤ n from mem_range.mp hi))
  · exact mul_nonneg (charge_nonneg _ _) (Real.sqrt_nonneg _)

open Classical in
theorem missed_fraction {ω : Stream} {K : ℕ} (h : ω ∈ boundedCharge K) :
    Tendsto (fun n ↦ ((n - Nat.count (keep ω) n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ (K : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := card_filter_add_card_filter_not (s := range n) (p := keep ω)
  rw [card_range] at he
  rw [Nat.count_eq_card_filter_range, show n - #{i ∈ range n | keep ω i} =
    #{i ∈ range n | ¬ keep ω i} from Nat.sub_eq_of_eq_add' he.symm]
  refine (div_le_div_of_nonneg_right (deleted_le h n) (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
    Real.mul_self_sqrt (by positivity)]

theorem bounded_infinite {ω : Stream} {K : ℕ} (h : ω ∈ boundedCharge K) :
    (Set.ofPred (keep ω)).Infinite := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop (2 * (N + 1))).and
    ((missed_fraction h).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hn' : 0 < n := by omega
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at he
  have hc : (n - Nat.count (keep ω) n) * 2 < n := by exact_mod_cast he
  rw [Nat.count_eq_card_filter_range] at hc
  by_contra! hb
  have hs : (range n).filter (keep ω) ⊆ range (N + 1) := fun i hi ↦
    mem_range.mpr (Nat.lt_succ_of_le (hb i (mem_filter.mp hi).2))
  have hle : #{i ∈ range n | keep ω i} ≤ N + 1 := (card_le_card hs).trans (card_range _).le
  have hh := (Nat.sub_le_sub_left hle n)
  have hhh : (n - (N + 1)) * 2 < n := (Nat.mul_le_mul_right 2 hh).trans_lt hc
  omega

theorem bounded_sparse {ω : Stream} {K : ℕ} (h : ω ∈ boundedCharge K) :
    SparseDeletion.Sparse (Nat.nth (keep ω)) := by
  classical
  let s := Nat.nth (keep ω)
  have hs := Nat.nth_strictMono (bounded_infinite h)
  refine ⟨hs, ?_⟩
  have ht : Tendsto (fun n ↦ ((s n - n : ℕ) : ℝ) / s n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.count_nth_of_infinite (bounded_infinite h)] using
      (missed_fraction h).comp hs.tendsto_atTop
  have hu := ht.div (tendsto_const_nhds.sub ht) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  rw [zero_div] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : n ≤ s n := hs.id_le _
  have hp := hn.trans_le he
  change ((s n - n : ℕ) : ℝ) / s n / (1 - ((s n - n : ℕ) : ℝ) / s n) =
    ((s n - n : ℕ) : ℝ) / n
  rw [Nat.cast_sub he]
  have hden : 1 - ((s n : ℝ) - n) / s n = n / (s n : ℝ) := by field_simp; ring
  rw [hden]
  field_simp

end RokickiConstant.EvenSquares
