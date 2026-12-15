/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformTargets
import research.RootGridPrefix

/-! # Multiplication by two rotates a rational digit block -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

theorem digit_of_congr {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (he : (a : ZMod q) = b) (k : ℕ) : rootGridDigit a q k = rootGridDigit b q k := by
  obtain ⟨t,ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he.symm
  have h₀ : (a:ℝ) - b = q*t := by exact_mod_cast ht
  have h₁ : (2:ℝ)^(k+1)*(a/q) = 2^(k+1)*(b/(q:ℝ)) + ((2*(2:ℤ)^k*t:ℤ):ℝ) := by
    push_cast
    rw [pow_succ]
    field_simp
    linear_combination h₀
  unfold rootGridDigit
  rw [h₁,Int.floor_add_intCast]
  simp [Int.add_emod,mul_assoc]

theorem digit_shift (a : ℤ) (q s k : ℕ) :
    rootGridDigit (2^s*a) q k = rootGridDigit a q (s+k) := by
  unfold rootGridDigit
  rw [show s+k+1 = s+(k+1) by omega,pow_add]
  push_cast
  congr 3
  ring

theorem weight_rotate {q P : ℕ} {a b : ℤ} (hq : 0 < q) (hp : 0 < P)
    (hd : q ∣ 2^P-1) (s : ℕ) (he : (b : ZMod q) = 2^s * a) :
    ∑ k ∈ range P, rootGridDigit b q k = ∑ k ∈ range P, rootGridDigit a q k := by
  have hu : (b : ZMod q) = ((2^s*a:ℤ):ZMod q) := by push_cast; exact he
  simp_rw [digit_of_congr hq hu,digit_shift]
  have hm := ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hd).symm
  have ht (i : ℕ) : rootGridDigit a q (P+i) = rootGridDigit a q i := by
    rw [Nat.add_comm,rootGridPeriodLaw_proof a q P hq hp hm]
  have hz := congrArg (fun r ↦ ∑ l ∈ range r, rootGridDigit a q l) (Nat.add_comm s P)
  rw [sum_range_add,sum_range_add] at hz
  simp_rw [ht] at hz
  omega

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.weight_rotate
