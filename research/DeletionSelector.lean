/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionPairs

/-! # Retaining one digit from each selected pair and every other digit -/

open Filter Topology Finset Real
namespace RokickiConstant.SparseDeletion

/-- First source position contributing to output slot m. -/
noncomputable def start (m : ℕ) := m + earlier m

open Classical in
/-- The switch selects the left digit (one) when true and the right (zero)
otherwise. Outside a chosen pair there is just one digit to use. -/
noncomputable def selector (a : ℕ → Prop) (m : ℕ) : ℕ :=
  start m + if m ∈ Set.range pairSlot ∧ ¬ a (earlier m) then 1 else 0

open Classical in
theorem start_step (m : ℕ) :
    start (m + 1) = start m + 1 + if m ∈ Set.range pairSlot then 1 else 0 := by
  simp only [start, earlier, Nat.count_succ]
  omega

theorem selector_bounds (a : ℕ → Prop) (m : ℕ) :
    start m ≤ selector a m ∧ selector a m < start (m + 1) := by
  classical
  rw [start_step, selector]
  split_ifs <;> first | omega | tauto

theorem start_cover (i : ℕ) : ∃ m, start m ≤ i ∧ i < start (m + 1) := by
  have he : ∃ m, i < start (m + 1) := ⟨i, by unfold start; omega⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  cases hx : Nat.find he with
  | zero => simp [start, earlier]
  | succ k => exact le_of_not_gt fun hn ↦
      (Nat.not_lt.mpr (Nat.find_min' he (show i < start (k + 1) from hn))) (by omega)

theorem selector_sparse (a : ℕ → Prop) : Sparse (selector a) := by
  refine ⟨strictMono_nat_of_lt_succ fun m ↦
    (selector_bounds a m).2.trans_le (selector_bounds a (m + 1)).1, ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ 3 / sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hu : selector a n - n ≤ n.sqrt + 2 := by
    have := earlier_le n
    unfold selector start
    split <;> omega
  have h1 : 1 ≤ sqrt n := by simpa using sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hb : ((selector a n - n : ℕ) : ℝ) ≤ 3 * sqrt n := by
    have he : ((selector a n - n : ℕ) : ℝ) ≤ (n.sqrt : ℝ) + 2 := by exact_mod_cast hu
    linarith [nat_sqrt_le_real_sqrt (a := n)]
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  exact (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)).trans_eq (by
    rw [mul_assoc, mul_self_sqrt (Nat.cast_nonneg n)])

theorem pair_choice (a : ℕ → Prop) (k : ℕ) :
    (a k → selector a (pairSlot k) = pairSlot k + k) ∧
    (¬ a k → selector a (pairSlot k) = pairSlot k + k + 1) := by
  classical
  simp only [selector, start, earlier_pair]
  constructor <;> intro h <;> simp [h]

theorem outside_choice (a : ℕ → Prop) {m : ℕ} (hm : m ∉ Set.range pairSlot) :
    selector a m = start m := by simp [selector, hm]

end RokickiConstant.SparseDeletion
