/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighPrimeTargets
import research.PrimeLagHighMoment
import research.PrimeLagBandRate

/-! # The signed one-sided power as a short sum of shifted products -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

variable {r : ℕ}

private theorem expand (r n H : ℕ) (right : Bool) :
    let Y := oddPrime n
    let Z := oddPrime (2*n)
    ∑ p ∈ intervalPrimes Y Z, side r n H right p ^ (2*r) =
      ∑ a ∈ assignments (2*r) H, (∏ i, turnRe (a i)) *
        ∑ p ∈ intervalPrimes Y Z, ∏ i, clipped (level r n) Y Z (offset right p (a i)) := by
  intro Y Z
  simp_rw [mul_sum]
  rw [sum_comm (s := assignments (2*r) H)]
  refine sum_congr rfl fun p _ ↦ ?_
  let f (_ : Fin (2*r)) (a : ℕ) := turnRe a * clipped (level r n) Y Z (offset right p a)
  have he := prod_univ_sum (fun _ : Fin (2*r) ↦ Ioc 0 H) f
  simp only [f,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib] at he
  exact he

theorem raw_compare (hv : rate r (2*r)) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log n)^A → ∀ right : Bool,
      ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)), side r n H right p ^ (2*r) ≤
        n * (∑ a ∈ assignments (2*r) H, (∏ i, turnRe (a i)) * anchorMean (level r n) a) + n := by
  filter_upwards [hv A (A*(2*r)),log_top.eventually_ge_atTop 1] with n h hl H hH right
  have hp := zero_lt_one.trans_le hl
  let D := (n:ℝ)/(log n)^(A*(2*r))
  have hD : (∑ _ ∈ assignments (2*r) H, D) ≤ n := by
    simp only [sum_const,nsmul_eq_mul,assignments,Fintype.card_piFinset,Nat.card_Ioc,
      Nat.sub_zero,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
    unfold D
    rw [pow_mul (log n) A (2*r)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hH (2*r))
      (by positivity : 0 ≤ (n:ℝ)/((log n)^A)^(2*r))).trans_eq ?_
    field_simp
  rw [expand]
  refine le_trans ?_ (add_le_add le_rfl hD)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a ha ↦ ?_
  have hu := h H hH a (fun i ↦ (mem_Ioc.mp (Fintype.mem_piFinset.mp ha i)).2) right
  dsimp only at hu
  have ht : |∏ i, turnRe (a i)| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ turn_abs_le _)
  rw [← sub_le_iff_le_add',mul_left_comm (n:ℝ),← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans
    ((le_div_iff₀' (by positivity : 0 < (log n)^(A*(2*r)))).mpr hu)

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.raw_compare
