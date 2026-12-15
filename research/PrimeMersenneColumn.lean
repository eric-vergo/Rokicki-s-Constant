/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMersenneWeightTargets
import research.PrimeSwitchUniformOrbit
import research.PrimeSwitchUniformBlock

/-! # A whole column of the squared Mersenne orbit -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

variable {H q : ℕ}

private theorem lifted_power (he : 2^H = q+1) (i j : ℕ) :
    (2 : ZMod (q^2))^(H*j+i) = ↑(2^i+(2^i*j%q)*q : ℕ) := by
  have hu : (2 : ZMod (q^2))^H = q+1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using
      congrArg (Nat.cast (R := ZMod (q^2))) he
  have hz : (q : ZMod (q^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have hx : (2 : ZMod (q^2))^(H*j) = 1 + (j : ZMod (q^2))*q := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,pow_add,ih,hu,Nat.cast_succ]
      linear_combination j*hz
  have ht := congrArg (Nat.cast (R := ZMod (q^2))) (Nat.mod_add_div (2^i*j) q)
  rw [pow_add,hx]
  push_cast at ht ⊢
  linear_combination -(q : ZMod (q^2))*ht + ((2^i*j/q:ℕ) : ZMod (q^2))*hz

theorem column_sum (hH : 0 < H) (hq : 0 < q) (he : 2^H = q+1) (i : ℕ) :
    ∑ j ∈ range q, rootGridDigit 1 (q^2) (H*j+i) =
      ∑ r ∈ range q, rootGridDigit (↑(2^i+r*q:ℕ)) (q^2) 0 := by
  have hc : q.Coprime 2 := odd_of_period hH (by rw [he,Nat.add_sub_cancel])
  let F (j : ℕ) := (2^i*j)%q
  have hi : Set.InjOn F (range q : Finset ℕ) := by
    intro j hj k hk h
    have h₀ : 2^i*j ≡ 2^i*k [MOD q] := h
    exact (Nat.ModEq.cancel_left_of_coprime (hc.pow_right i).gcd_eq_one h₀).eq_of_lt_of_lt
      (mem_range.mp hj) (mem_range.mp hk)
  have him : (range q).image F = range q := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ hq)
    rw [card_image_of_injOn hi]
  conv_rhs => rw [← him,sum_image hi]
  refine sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← add_zero (H*j+i),← digit_shift]
  apply digit_of_congr (by positivity)
  push_cast
  unfold F
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one] using
    lifted_power he i j

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.column_sum
