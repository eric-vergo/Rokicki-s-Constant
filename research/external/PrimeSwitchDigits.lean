/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchDyadicTargets
import research.external.PrimeSwitch

/-! # Changes in the actual fractional bits of the original value -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch
open Template

theorem dyadic_bit (u : ℤ) {t i : ℕ} (hi : t ≤ i) :
    fractionalBit (rokickiConstant - u/(2:ℝ)^t) i = (rokickiDigit i : ℤ) := by
  have hp : 0 ≤ rokickiConstant := by unfold rokickiConstant; positivity
  have h₀ : fractionalBit rokickiConstant i = (rokickiDigit i : ℤ) := by
    unfold fractionalBit
    rw [← Int.natCast_floor_eq_floor (by positivity),← nat_floor_two_pow_succ_mul_rokickiConstant_mod_two,
      Int.natCast_mod,Nat.cast_ofNat]
  let k := (2:ℤ)^(i-t) * u
  have he : (2:ℝ)^(i+1) * (rokickiConstant - u/(2:ℝ)^t) =
      (2:ℝ)^(i+1)*rokickiConstant + ((-2*k:ℤ):ℝ) := by
    unfold k
    push_cast
    rw [show i+1 = t + (i-t) + 1 by omega,pow_succ,pow_add]
    field_simp
    ring
  rw [← h₀,fractionalBit,fractionalBit,he,Int.floor_add_intCast]
  omega

private theorem change_lower (b n : ℕ) (u : ℤ) {t : ℕ} (ht : t ≤ b) :
    directed b n 1 0 ≤ changes (rokickiConstant - u/(2:ℝ)^t) b (b+n-1) := by
  refine card_le_card ?_
  intro i hi
  obtain ⟨hm,h₀,h₁⟩ := mem_filter.mp hi
  have h := ht.trans (mem_Ico.mp hm).1
  refine mem_filter.mpr ⟨hm,?_⟩
  rw [dyadic_bit u h,dyadic_bit u (by omega),h₀,h₁]
  norm_num

theorem dyadicLaw_proof : dyadicLaw := by
  obtain ⟨c,hc,hs⟩ := shellLaw_proof
  refine ⟨c,hc,?_⟩
  filter_upwards [hs 0 le_rfl] with n hn u t ht
  rw [two_mul]
  exact (hn 1 (by decide) (by simp) 0 (by decide)).trans (Nat.cast_le.mpr (change_lower n n u ht))

theorem originalLaw_proof : originalLaw := by
  obtain ⟨c,hc,hs⟩ := prefixLaw_proof
  refine ⟨c,hc,?_⟩
  filter_upwards [hs 0 le_rfl] with n hn
  have h := change_lower 0 n 0 (le_refl 0)
  simp only [Int.cast_zero,zero_div,sub_zero,zero_add] at h
  exact (hn 1 (by decide) (by simp) 0 (by decide)).trans (Nat.cast_le.mpr h)

#print dyadicLaw
#print originalLaw

end RokickiConstant.MarkedMoments.Lag.Switch
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.dyadic_bit
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.dyadicLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.originalLaw_proof
