/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapGroupTargets

/-! # Group existence at every sufficiently late start -/

open Finset
namespace RokickiConstant.GapModel.Schedule

variable {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} {a b : ℕ}

theorem threshold_lt (S : Schedule M N h) (i : ℕ) : S.B i < (S.level i).lift :=
  lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left (S.B i) (S.level i).length_pos)
    (S.level i).large

theorem threshold_lt_power (S : Schedule M N h) (i : ℕ) : S.B i < 2^S.J i :=
  (S.threshold_lt i).trans_le ((S.lift_le i).trans
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)))

theorem group_from (ha : S.cut 0 ≤ a) : ∃ b, S.Group a b := by
  classical
  by_cases h : S.isolated a
  · have ht := S.J_min (S.idx a)
    exact ⟨a + S.width a, ha, by unfold width; omega, h.1, fun _ ↦ rfl, fun h' ↦ (h' h).elim⟩
  let j := S.idx a
  let P := fun i ↦ i ∈ Ico a (a+(S.level j).K) ∧ S.B j < step primes i
  have he : ∃ i, P i := (S.valid _ _ (S.cut_idx ha)).2.2.2.2.2.2
  let t := Nat.find he
  have hp : P t := Nat.find_spec he
  obtain ⟨hl,hu⟩ := mem_Ico.mp hp.1
  have hprev (i : ℕ) (hi : i ∈ Ico a t) : step primes i ≤ S.B j := by
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
    exact le_of_not_gt fun hg ↦ Nat.find_min he h₂ ⟨mem_Ico.mpr ⟨h₁, h₂.trans hu⟩, hg⟩
  have ht : t < S.cut (j+1) := by
    by_contra! hbad
    have hh : a < S.cut (j+1) := S.lt_cut a
    have hv := hprev (S.cut (j+1)-1) (mem_Ico.mpr (by omega))
    have hs := S.seam (j+1)
    have hw := S.threshold_lt_power j
    rw [S.succ, pow_succ] at hs
    omega
  exact ⟨t+1, ha, by omega, ht, fun h' ↦ (h h').elim, fun _ ↦ ⟨hu,hprev,hp.2⟩⟩

theorem partitionLaw_proof : partitionLaw := by
  intro M N h S
  choose! f hf using fun a (ha : S.cut 0 ≤ a) ↦ group_from ha
  let e := Nat.rec (motive := fun _ ↦ ℕ) (S.cut 0) (fun _ a ↦ f a)
  have he (i : ℕ) : S.cut 0 ≤ e i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (hf _ ih).pos.le
  exact ⟨e, rfl, fun i ↦ hf _ (he i)⟩

theorem Group.stage (G : S.Group a b) {n : ℕ} (hn : n ∈ Ico a b) : S.idx n = S.idx a :=
  S.idx_eq ((S.cut_idx G.late).trans (mem_Ico.mp hn).1)
    ((mem_Ico.mp hn).2.trans_le G.within)

theorem Group.size (G : S.Group a b) : b ≤ a + S.width a := by
  by_cases h : S.isolated a
  · exact (G.full h).le
  exact (G.packed h).1.trans (Nat.add_le_add_left (S.length_le _) a)

end RokickiConstant.GapModel.Schedule
