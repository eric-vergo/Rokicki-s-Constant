/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionExactTargets

/-! # Choosing the first gap beyond an arbitrary coefficient height -/

open Filter Topology
namespace RokickiConstant.SparseDeletion

theorem gap_choice {d : ℕ} (hd : 0 < d) (N : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∃ k ≥ N,
      (2 : ℝ)^scaleIndex k ≤ (H : ℝ)^(2*d) ∧
      (H : ℝ)^(2*d) ≤ (2 : ℝ)^scaleIndex (k+1) := by
  filter_upwards [eventually_ge_atTop (2 ^ scaleIndex N)] with H hH
  have h1 : 1 ≤ H := (by positivity : 0 < 2 ^ scaleIndex N).trans_le hH
  have h0 : 2 ^ scaleIndex N ≤ H ^ (2*d) :=
    hH.trans (le_self_pow₀ h1 (by positivity))
  have he : ∃ k, H^(2*d) < 2 ^ scaleIndex k := by
    refine ⟨H^(2*d), ?_⟩
    exact (pairSlot_rapid.1.id_le _).trans_lt ((Nat.lt_succ_self _).trans
      (Nat.lt_two_pow_self))
  let j := Nat.find he
  have hj : H^(2*d) < 2 ^ scaleIndex j := Nat.find_spec he
  have hn : N < j := by
    by_contra! hl
    have hu : scaleIndex j ≤ scaleIndex N := Nat.succ_le_succ (pairSlot_rapid.1.monotone hl)
    exact hj.not_ge ((Nat.pow_le_pow_right (by decide) hu).trans h0)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hl : 2 ^ scaleIndex k ≤ H^(2*d) := le_of_not_gt (Nat.find_min he
    (show k < j by omega))
  rw [hk] at hj
  exact ⟨k, by omega, by exact_mod_cast hl, by exact_mod_cast hj.le⟩

end RokickiConstant.SparseDeletion
