/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapEditCount
import research.GapLocalBounds

/-! # Covering packed groups by neighborhoods of short gaps and stage changes -/

open Finset
namespace RokickiConstant.GapModel.Schedule

variable {M N : ℕ} {h : ℕ → ℕ} (S : Schedule M N h) {a b n q : ℕ}

noncomputable def exponent (n : ℕ) := S.J (S.idx n)

noncomputable def events (n : ℕ) : Finset ℕ :=
  insert (S.cut (S.idx n+1)) (insert (S.cut (S.idx n+2))
    ((range (4*n)).filter (fun i ↦ step primes i ≤ 2*S.ceiling (4*n))))

theorem exponent_mono : Monotone S.exponent := S.J_mono.monotone.comp S.idx_mono

theorem exponent_sq (hn : S.cut 0 ≤ n) : S.exponent n ^ 2 ≤ n :=
  (S.valid _ _ (S.cut_idx hn)).1

theorem event_card (hn : S.cut 0 ≤ n) :
    S.exponent n ^ 2 * (S.events n).card ≤ 4*n + 2*S.exponent n ^ 2 := by
  have hh : S.cut 0 ≤ 4*n := by omega
  have hu := (S.valid _ _ (S.cut_idx hh)).2.2.2.2.2.1
  have hm : S.exponent n ≤ S.J (S.idx (4*n)) := S.exponent_mono (by omega)
  let A := (range (4*n)).filter (fun i ↦ step primes i ≤ 2*S.ceiling (4*n))
  have he : S.exponent n ^ 2 * A.card ≤ 4*n := by
    unfold A
    rw [ceiling, ite_eq_left hh]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)).trans hu
  have hc : (S.events n).card ≤ A.card + 1 + 1 := by
    unfold events
    exact (card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) _)
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [mul_add, mul_add, mul_one]
  omega

theorem Group.width_bound {S : Schedule M N h} (G : S.Group a b)
    (hq : q ∈ Ico a b) (hnq : q ∈ Icc n (2*n)) :
    S.exponent n / 2 ≤ S.width a ∧ S.width a ≤ S.exponent n := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hnq
  have hm := S.exponent_mono hl
  have ht : S.idx q ≤ S.idx n+1 := (S.idx_mono (by omega : q ≤ 4*n)).trans (S.idx_quad n)
  have hv := S.J_mono.monotone ht
  rw [S.succ] at hv
  unfold width exponent at *
  rw [← G.stage hq]
  omega

theorem Group.near_event {S : Schedule M N h} (G : S.Group a b)
    (hn : S.cut 0 ≤ n) (hq : q ∈ Ico a b) (hnq : q ∈ Icc n (2*n)) (hi : ¬S.isolated a) :
    q ∈ near (S.events n) (S.exponent n) := by
  have hw := (G.width_bound hq hnq).2
  have hb := G.size
  obtain ⟨hl,hu⟩ := mem_Icc.mp hnq
  have hq' := mem_Ico.mp hq
  have hj : S.exponent n ≤ n := by
    have := S.J_min (S.idx n)
    have hs := S.exponent_sq hn
    unfold exponent at *
    nlinarith
  unfold isolated at hi
  push Not at hi
  by_cases hs : a+S.width a ≤ S.cut (S.idx a+1)
  · obtain ⟨i, hI, hh⟩ := hi hs
    have := mem_Ico.mp hI
    apply mem_biUnion.mpr
    refine ⟨i, ?_, mem_Icc.mpr (by omega)⟩
    unfold events
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_range.mpr (by omega), hh.trans (Nat.mul_le_mul_left _ (S.ceiling_mono (by omega)))⟩))
  · have hlo : S.idx n ≤ S.idx a := by rw [← G.stage hq]; exact S.idx_mono hl
    have hhi : S.idx a ≤ S.idx n+1 := by
      rw [← G.stage hq]
      exact (S.idx_mono (by omega : q ≤ 4*n)).trans (S.idx_quad n)
    apply mem_biUnion.mpr
    refine ⟨S.cut (S.idx a+1), ?_, mem_Icc.mpr (by have := G.within; omega)⟩
    rcases (show S.idx a = S.idx n ∨ S.idx a = S.idx n + 1 by omega) with h|h <;>
      simp [events, h]

end RokickiConstant.GapModel.Schedule
