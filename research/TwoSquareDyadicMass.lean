/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.TwoSquareDilationTargets
import research.TwoSquarePacking

/-! # Dyadic mass from primes one modulo four -/

open Finset
namespace RokickiConstant.TwoSquare
noncomputable section

theorem B_nonneg (n : ℕ) : 0 ≤ B n := by unfold B; positivity

theorem B_le (n : ℕ) : B n ≤ n := by
  have ht : support n ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨hl,h⟩ := mem_support.mp hx
    exact mem_Icc.mpr ⟨h.1,hl⟩
  have hc : (Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  rw [B,← card_support]
  exact_mod_cast (card_le_card ht).trans_eq hc

theorem B_mono : Monotone B := by
  intro m n h
  simp only [B,← card_support]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro s hs
  obtain ⟨hl,hx⟩ := mem_support.mp hs
  exact mem_support.mpr ⟨hl.trans h,hx⟩

def mass (j : ℕ) : ℝ := ∑ k ∈ range j, B (2^k) / 2^k

theorem mass_large (M : ℝ) : ∃ j, M < mass j := by
  obtain ⟨T,hT,ht⟩ := class_recip 0 (by decide) (2*M)
  let j := T.sup (Nat.log 2) + 2
  let w (p k : ℕ) : ℝ := if p ≤ 2^k then 1/2^k else 0
  have hw (p k : ℕ) : 0 ≤ w p k := by unfold w; split <;> positivity
  have hu (p : ℕ) (hp : p ∈ T) : (p:ℝ)⁻¹ ≤ 2 * ∑ k ∈ range j, w p k := by
    have hl : Nat.log 2 p ≤ T.sup (Nat.log 2) := le_sup (f := Nat.log 2) hp
    have hq := (hT p hp).1.pos
    have hg : 2^Nat.log 2 p ≤ (p:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hq.ne'
    have hh := single_le_sum (s := range j) (f := w p) (fun k _ ↦ hw p k)
      (show Nat.log 2 p + 1 ∈ range j by rw [mem_range]; unfold j; omega)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    unfold w
    rw [ite_eq_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le,pow_succ]
    field_simp
    linarith
  have hv (k : ℕ) : ∑ p ∈ T, w p k ≤ B (2^k) / 2^k := by
    have hsub : T.filter (fun p ↦ p ≤ 2^k) ⊆ support (2^k) := by
      intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      obtain ⟨hpr,hd⟩ := hT p hp
      exact mem_support.mpr ⟨hl,hpr.isSumTwoSq (by omega)⟩
    unfold w
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div,B,← card_support]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)
  have h := ht.trans_le (sum_le_sum hu)
  rw [← mul_sum,sum_comm] at h
  exact ⟨j,lt_of_mul_lt_mul_left (h.trans_le
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ ↦ hv k)) (by norm_num))) (by norm_num)⟩

end
end RokickiConstant.TwoSquare
