/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandPartition

/-! # Support of the independently truncated squarefree divisor test -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem cap_sum (b N : ℕ) :
    (∑ j ∈ range N, ((b:ℝ)+j)/2^j) + (2*((b:ℝ)+N)+2)/2^N = 2*b + 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,Nat.cast_succ,pow_succ]
    rw [← ih,add_assoc]
    congr 1
    ring

private theorem part_log {y b : ℕ} (hy : 1 ≤ y) {s : Fin (y+1) → Finset ℕ}
    (hs : s ∈ selections y b) (j : Fin (y+1)) :
    ∑ p ∈ s j, log p ≤ (((b:ℝ)+j.val)/2^j.val) * log y := by
  refine (sum_le_card_nsmul (s j) _ (log y / 2^j.val) ?_).trans ?_
  · intro p hp
    have hu := (mem_filter.mp ((part_sub hs j).1 hp)).2
    have h := Real.log_le_log (show 0 < (p:ℝ)^(2^j.val:ℕ) from
      pow_pos (by exact_mod_cast hu.1.pos) _)
      (show (p:ℝ)^(2^j.val:ℕ) ≤ y by exact_mod_cast hu.2.1)
    rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at h
    exact (le_div_iff₀ (by positivity)).mpr h
  rw [nsmul_eq_mul]
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast hy)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (part_sub hs j).2) (by positivity)).trans_eq ?_
  rw [Nat.cast_add]
  ring

theorem selected_bound {y b : ℕ} (hy : 1 ≤ y) {s : Fin (y+1) → Finset ℕ}
    (hs : s ∈ selections y b) : period (selected s) ≤ y^(2*b+2) := by
  have hp (p : ℕ) (h : p ∈ selected s) : (0:ℝ) < p := by
    exact_mod_cast (mem_filter.mp (selected_sub hs h)).2.pos
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast hy)
  have hu := (cap_sum b (y+1)).le
  have h₁ := (le_add_of_nonneg_right (by positivity)).trans hu
  have h₂ : (∏ p ∈ selected s, (p:ℝ)) ≤ (y:ℝ)^(2*b+2:ℕ) := by
    rw [← log_le_log_iff (prod_pos hp) (by positivity : (0:ℝ)<(y:ℝ)^(2*b+2:ℕ)),
      Real.log_prod (fun p h ↦ (hp p h).ne'),Real.log_pow,selected,
      sum_biUnion (part_disjoint hs)]
    refine (sum_le_sum fun j _ ↦ part_log hy hs j).trans ?_
    rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun j ↦ ((b:ℝ)+j)/2^j)]
    exact mul_le_mul_of_nonneg_right (by push_cast; exact h₁) hl
  unfold period
  rw [← Nat.cast_prod] at h₂
  exact_mod_cast h₂

theorem supportLaw_proof : supportLaw := by
  intro y b hy
  exact ⟨fun _ hs ↦ ⟨selected_sub hs,selected_bound hy hs⟩,part_unique,test_expand y b⟩

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.supportLaw_proof
