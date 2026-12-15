/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformRotation

/-! # A complete orbit of lifts modulo the squared Mersenne number -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

variable {q H : ℕ}

private theorem lift_formula (he : 2^H = q+1) (k : ℕ) :
    (2 : ZMod (q^2))^(H*k) = 1 + (k : ZMod (q^2))*q := by
  have ht : (2 : ZMod (q^2))^H = q+1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using
      congrArg (Nat.cast (R := ZMod (q^2))) he
  have hz : (q : ZMod (q^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,pow_add,ih,ht,Nat.cast_succ]
    linear_combination k*hz

theorem square_period (he : 2^H = q+1) : q^2 ∣ 2^(H*q)-1 := by
  have ht : (2 : ZMod (q^2))^(H*q) = 1 := by
    rw [lift_formula he q,← sq,← Nat.cast_pow,ZMod.natCast_self,add_zero]
  apply (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  exact ht.symm

private theorem square_lift (hq : 0 < q) (he : 2^H = q+1)
    (hH : 0 < H) (i : ℕ) (z : ℤ) :
    ∃ s : ℕ, (2 : ZMod (q^2))^s = 2^i + z*q := by
  let : NeZero (q^2) := ⟨by positivity⟩
  have hp := (ZMod.natCast_eq_natCast_iff ..).mpr
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (square_period he)).symm
  push_cast at hp
  let v := (2 : ZMod (q^2))^((H*q-1)*i)
  have hv : (2 : ZMod (q^2))^i*v = 1 := by
    unfold v
    rw [← pow_add,show i+(H*q-1)*i = (H*q)*i by
      rw [Nat.add_comm,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ H*q from Nat.mul_pos hH hq)],pow_mul,hp,one_pow]
  let k := (z*v : ZMod (q^2)).val
  refine ⟨i+H*k,?_⟩
  rw [pow_add,lift_formula he k,show (k : ZMod (q^2)) = z*v from ZMod.natCast_zmod_val _]
  linear_combination z*q*hv

theorem orbitWeightLaw_proof : orbitWeightLaw := by
  intro H M hH hM hd i j
  let q := 2^H-1
  have hq : 0 < q := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have he : 2^H = q+1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have hm : M*(q^2/M) = q^2 := Nat.mul_div_cancel' (dvd_pow hd (by decide : 2 ≠ 0))
  have hv : q^2/M = q*(q/M) := by
    apply Nat.eq_of_mul_eq_mul_left hM
    rw [hm,show M*(q*(q/M)) = q*(M*(q/M)) by ring,Nat.mul_div_cancel' hd,sq]
  obtain ⟨s,hs⟩ := square_lift hq he (by omega) i (j*(q/M:ℕ))
  change ∑ k ∈ range (H*q), rootGridDigit (2^i*1+j*(q^2/M:ℕ)) (M*(q^2/M)) k =
    ∑ k ∈ range (H*q), rootGridDigit 1 (M*(q^2/M)) k
  rw [hm]
  apply weight_rotate (by positivity) (by positivity) (square_period he) s
  rw [hv]
  push_cast at hs ⊢
  rw [hs]
  ring

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.square_period
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.orbitWeightLaw_proof
