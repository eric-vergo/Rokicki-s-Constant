/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimePairBandTargets
import Mathlib.Analysis.PSeries

/-! # The divisor loss has a bounded mean on proportional bands -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg

private theorem sqrt_sum (b : ℕ) : ∑ d ∈ Ioc 0 b, 1 / √(d:ℝ) ≤ 2 * √(b:ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), Nat.cast_succ]
    have hp := Real.sqrt_pos.mpr (by positivity : 0 < (b:ℝ)+1)
    have ht := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) :
      (b:ℝ) ≤ b+1)
    have hs : 1 / √((b:ℝ)+1) ≤ 2 * √((b:ℝ)+1) - 2 * √(b:ℝ) := by
      rw [div_le_iff₀ hp]
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (b:ℝ)+1),
        Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) b), sq_nonneg (√((b:ℝ)+1) - √(b:ℝ))]
    linarith

private theorem multiples (a b d : ℕ) (hab : a ≤ b) (hd : 0 < d) :
    (((Ioc a b).filter fun n ↦ n ≠ 0 ∧ d ∣ n).card : ℝ) ≤
      ((b-a:ℕ) : ℝ) / d + 1 := by
  have hi : Ioc a b = Ico (a+1) (b+1) := by ext n; simp
  rw [hi, ← sum_boole, sum_Ico_eq_sub _ (by omega), sum_boole, sum_boole,
    Nat.card_multiples', Nat.card_multiples', Nat.cast_sub hab]
  have hb : (b/d:ℕ)*d ≤ b := Nat.div_mul_le_self b d
  have ha : a < (a/d+1)*d := Nat.lt_mul_div_succ a hd |>.trans_eq (mul_comm ..)
  have hb' : ((b/d:ℕ):ℝ) * d ≤ b := by exact_mod_cast hb
  have ha' : (a:ℝ) < (((a/d:ℕ):ℝ)+1)*d := by exact_mod_cast ha
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith

theorem pairLossLaw_proof : pairLossLaw := by
  let f (d : ℕ) := 1 / (d:ℝ)^(3/2:ℝ)
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  let C := ∑' d : ℕ, f d
  refine ⟨max C 2, lt_of_lt_of_le (by norm_num) (le_max_right ..), ?_⟩
  intro a b hab
  have he (n) (hn : n ∈ Ioc a b) :
      pairLoss n = ∑ d ∈ Ioc 0 b, if n ≠ 0 ∧ d ∣ n then 1 / √(d:ℝ) else 0 := by
    have hnb := mem_Ioc.mp hn
    have hp : 0 < n := by omega
    rw [← sum_filter, pairLoss]
    refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    exact ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,
      (Nat.le_of_dvd hp h.1).trans hnb.2⟩,h.2,h.1⟩, fun h ↦ ⟨h.2.2,h.2.1⟩⟩
  rw [sum_congr rfl he, sum_comm]
  have ht (d) (hd : d ∈ Ioc 0 b) :
      (∑ n ∈ Ioc a b, if n ≠ 0 ∧ d ∣ n then 1 / √(d:ℝ) else 0) ≤
        ((b-a:ℕ):ℝ)*f d + 1 / √(d:ℝ) := by
    have hp : 0 < d := (mem_Ioc.mp hd).1
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (multiples a b d hab hp) (by positivity)).trans_eq ?_
    unfold f
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by positivity : 0 < (d:ℝ)),
      Real.rpow_one, Real.sqrt_eq_rpow]
    ring
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib, ← mul_sum, mul_add, mul_comm (max C 2) ((b-a:ℕ):ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((hf.sum_le_tsum _ (fun _ _ ↦ by unfold f; positivity)).trans (le_max_left ..))
    (by positivity)) ((sqrt_sum b).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (by positivity)))

end RokickiConstant.PrimeTupleSelberg
