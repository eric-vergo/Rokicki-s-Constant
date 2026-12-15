/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMersenneThreshold

/-! # Exact binary weight of the rational orbit at a squared Mersenne number -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private theorem columns (f : ℕ → ℕ) (H q : ℕ) :
    ∑ k ∈ range (H*q), f k = ∑ i ∈ range H, ∑ j ∈ range q, f (H*j+i) := by
  rw [sum_comm (s := range H)]
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ,sum_range_add,ih,Finset.sum_range_succ]

theorem mersenneWeightLaw_proof : mersenneWeightLaw := by
  intro H hH q
  have he : 2^H = q+1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have hn : 0 < H := by omega
  have hq : 1 < q := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hH; omega
  have ho : q % 2 = 1 := by have := dvd_pow_self 2 hn.ne'; omega
  have hx (i : ℕ) (hi : i ∈ range H) :
      ∑ j ∈ range q, rootGridDigit 1 (q^2) (H*j+i) = q/2+(if i = H-1 then 1 else 0) := by
    rw [mem_range] at hi
    have hl : 2^i < q := by
      have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ H by omega)
      rw [pow_succ] at ht
      omega
    rw [column_sum hn (by omega) he,threshold ho hl]
    by_cases hj : i = H-1
    · have ht : 2*2^i = q+1 := by rw [← pow_succ',show i+1=H by omega,he]
      rw [if_neg (by omega),if_pos hj]
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1+1 ≤ H by omega)
    rw [pow_succ',pow_succ'] at ht
    rw [if_pos (by omega),if_neg hj]
  rw [columns,sum_congr rfl hx,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    sum_ite_eq' _ (H-1),if_pos (mem_range.mpr (by omega))]
  have ht : 2*(q/2)+1 = q := by omega
  nlinarith only [congrArg (H * ·) ht,show H-2+2=H by omega]

theorem six_weight : ∑ k ∈ range 6, rootGridDigit 1 9 k = 3 := by
  have h : 2*(∑ k ∈ range 6, rootGridDigit 1 9 k) + (2-2) = 6 :=
    mersenneWeightLaw_proof 2 le_rfl
  omega

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.mersenneWeightLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.six_weight
