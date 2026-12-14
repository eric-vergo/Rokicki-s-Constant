/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapScheduleTargets

/-! # Indexing stages and the effective displacement ceiling -/

open Filter
namespace RokickiConstant.GapModel.Schedule

variable {M N : ℕ} {h : ℕ → ℕ} (S : Schedule M N h)

theorem cut_pos (i : ℕ) : 0 < S.cut i := by
  induction i with
  | zero => exact Nat.zero_lt_of_lt S.prefix_lt
  | succ i ih => have := S.spread i; omega

theorem cut_mono : StrictMono S.cut := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := S.cut_pos i
  have := S.spread i
  omega

theorem J_mono : StrictMono S.J :=
  strictMono_nat_of_lt_succ fun i ↦ by rw [S.succ]; omega

theorem J_min (i : ℕ) : 4 ≤ S.J i := S.start.trans (S.J_mono.monotone (Nat.zero_le i))

noncomputable def idx (n : ℕ) : ℕ := Nat.findGreatest (fun i ↦ S.cut i ≤ n) n

theorem idx_mono : Monotone S.idx :=
  fun _ _ h ↦ Nat.findGreatest_mono (fun _ hk ↦ hk.trans h) h

theorem le_idx {i n : ℕ} (hn : S.cut i ≤ n) : i ≤ S.idx n :=
  Nat.le_findGreatest ((S.cut_mono.id_le i).trans hn) hn

theorem cut_idx {n : ℕ} (hn : S.cut 0 ≤ n) : S.cut (S.idx n) ≤ n :=
  Nat.findGreatest_spec (P := fun i ↦ S.cut i ≤ n) (Nat.zero_le _) hn

theorem lt_cut (n : ℕ) : n < S.cut (S.idx n + 1) :=
  lt_of_not_ge fun h ↦ (Nat.lt_succ_self _).not_ge (S.le_idx h)

theorem idx_eq {i n : ℕ} (hl : S.cut i ≤ n) (hu : n < S.cut (i+1)) : S.idx n = i := by
  have h₀ := S.cut_idx ((S.cut_mono.monotone (Nat.zero_le _)).trans hl)
  exact le_antisymm (Nat.le_of_lt_succ (S.cut_mono.lt_iff_lt.mp (h₀.trans_lt hu))) (S.le_idx hl)

theorem idx_atTop : Tendsto S.idx atTop atTop :=
  tendsto_atTop.2 fun i ↦ (eventually_ge_atTop (S.cut i)).mono fun _ ↦ S.le_idx

theorem idx_quad (n : ℕ) : S.idx (4*n) ≤ S.idx n + 1 := by
  have hh := S.spread (S.idx n + 1)
  have ht := S.lt_cut n
  by_cases h₀ : S.cut 0 ≤ 4*n
  · exact Nat.le_of_lt_succ (S.cut_mono.lt_iff_lt.mp ((S.cut_idx h₀).trans_lt (by change 4*n < S.cut (S.idx n+1+1); omega)))
  · unfold idx
    rw [Nat.findGreatest_eq_zero_iff.mpr]
    · omega
    intro i _ _ hi
    exact h₀ ((S.cut_mono.monotone (Nat.zero_le i)).trans hi)

noncomputable def ceiling (n : ℕ) := if S.cut 0 ≤ n then 2^S.J (S.idx n) else (0 : ℕ)

theorem ceiling_mono : Monotone S.ceiling := by
  intro n m hnm
  unfold ceiling
  split
  · rename_i hn
    rw [ite_eq_left (hn.trans hnm)]
    exact Nat.pow_le_pow_right (by decide) (S.J_mono.monotone (S.idx_mono hnm))
  · exact Nat.zero_le _

theorem ceiling_le : S.ceiling ≤ h := by
  intro n
  unfold ceiling
  split
  · rename_i hn
    exact (S.valid _ _ (S.cut_idx hn)).2.1
  · exact Nat.zero_le _

theorem ceiling_grow : Tendsto S.ceiling atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (S.cut 0), S.idx_atTop.eventually_ge_atTop b] with n hn hb
  rw [ceiling, ite_eq_left hn]
  exact hb.trans ((S.J_mono.id_le _).trans Nat.lt_two_pow_self.le)

theorem ceiling_bounds : ∀ᶠ n in atTop,
    S.ceiling (2*n) ≤ 2*S.ceiling n ∧ (S.ceiling n : ℝ)^2 ≤ Real.log (n+2) := by
  filter_upwards [eventually_ge_atTop (S.cut 0)] with n hn
  rw [ceiling, ite_eq_left (by omega), ceiling, ite_eq_left hn, ← pow_succ', ← S.succ]
  refine ⟨Nat.pow_le_pow_right (by decide) (S.J_mono.monotone
    ((S.idx_mono (by omega : 2*n ≤ 4*n)).trans (S.idx_quad n))), ?_⟩
  push_cast
  rw [← pow_mul, Nat.mul_comm]
  exact (S.valid _ _ (S.cut_idx hn)).2.2.2.1

end RokickiConstant.GapModel.Schedule
