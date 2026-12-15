/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.CarryBlockTargets

/-! # A nonzero multiplier for the four-word test with carries -/

open Real Filter Finset
namespace RokickiConstant.MixedPower

private theorem digit_lt {b : ℕ} (hb : 2 ≤ b) (i : ℕ) : rokickiDigit i < b :=
  lt_of_le_of_lt (rokickiDigit_le_one i) hb

private theorem prefix_eq {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    (b:ℝ)^i * rokickiConstantBase b - primePrefix b i = expansionTail b rokickiDigit i := by
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
  simpa [primePrefix, rokickiConstantBase] using pow_mul_tsum_sub_expansionTail hb (digit_lt hb) i

private theorem word_eq {b : ℕ} (hb : 2 ≤ b) (L i : ℕ) :
    (b:ℝ)^L * expansionTail b rokickiDigit i =
      carryWord b L i + expansionTail b rokickiDigit (i+L) := by
  rw [← prefix_eq hb, ← prefix_eq hb, pow_add]
  unfold carryWord
  push_cast
  ring

/-- The largest shift cannot cancel, even if the four starts are consecutive. -/
theorem carry_multiplier {b u v w z : ℕ} (hb : 2 ≤ b)
    (hu : u < v) (hv : v < w) (hw : w < z) :
    b^z + 2*(b^u+b^v) ≤ 3*b^z + b^w ∧ 3*b^z+b^w ≤ b^(z+2) := by
  have h₁ := pow_le_pow_right₀ (show 1 ≤ b by omega) hu.le
  have h₂ : b^(v+1) ≤ b^z := pow_le_pow_right₀ (by omega) (by omega)
  rw [pow_succ] at h₂
  have h₃ : b^w ≤ b^z := pow_le_pow_right₀ (by omega) hw.le
  have h₄ := Nat.mul_le_mul_left (b^v) hb
  have h₅ := Nat.mul_le_mul_left (b^z) (Nat.pow_le_pow_left hb 2)
  rw [pow_add]
  norm_num at h₅
  constructor <;> omega

theorem carry_residual {b L u v w z : ℕ} (hb : 2 ≤ b) (hl : 4 ≤ L)
    (hu : u < v) (hv : v < w) (hw : w < z)
    (he : |3 * carryWord b L z + carryWord b L w -
      2 * (carryWord b L u + carryWord b L v)| ≤ (b:ℤ)^(L/4)) :
    let D := 3*b^z+b^w - 2*(b^u+b^v)
    ∃ a : ℤ, |(D:ℝ)*rokickiConstantBase b - a| ≤ 1 / (b:ℝ)^(L/4) := by
  intro D
  let m := L/4
  let f := expansionTail b rokickiDigit
  let t := 3*f z + f w - 2*(f u + f v)
  have ha : |(b:ℝ)^L * t| ≤ (b:ℝ)^m + 4 := by
    have hc : |3 * (carryWord b L z:ℝ) + carryWord b L w -
        2 * (carryWord b L u + carryWord b L v)| ≤ (b:ℝ)^m := by unfold m; exact_mod_cast he
    have ht : |3*f (z+L) + f (w+L) - 2*(f (u+L) + f (v+L))| ≤ 4 := by
      have h (i : ℕ) : f i ∈ Set.Icc (0:ℝ) 1 := expansionTail_mem_Icc hb (digit_lt hb) i
      rw [abs_le]
      constructor <;> linarith [(h (u+L)).1,(h (v+L)).1,(h (z+L)).1,(h (w+L)).1,
        (h (u+L)).2,(h (v+L)).2,(h (z+L)).2,(h (w+L)).2]
    refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add hc ht))
    apply le_of_eq
    congr 1
    unfold t f
    rw [mul_sub,mul_add,mul_left_comm _ 3,mul_left_comm _ 2,mul_add,word_eq hb,word_eq hb,
      word_eq hb,word_eq hb]
    ring
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb₁ : (1:ℝ) ≤ b := by linarith
  have hm : (2:ℝ) ≤ (b:ℝ)^m :=
    hb'.trans (le_self_pow₀ hb₁ (show m ≠ 0 by unfold m; omega))
  have hpow : ((b:ℝ)^m)^4 ≤ (b:ℝ)^L := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hb₁ (by unfold m; omega)
  have hq : (b:ℝ)^m + 4 ≤ ((b:ℝ)^m)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg ((b:ℝ)^m))]
  have hh : |t| ≤ 1 / (b:ℝ)^m := by
    rw [le_div_iff₀ (by positivity)]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<b^L)] at ha
    have hh := (mul_le_mul_of_nonneg_right hpow (abs_nonneg t)).trans (ha.trans hq)
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((b:ℝ)^m)^3)
    linarith only [hh]
  refine ⟨3*primePrefix b z + primePrefix b w - 2*(primePrefix b u + primePrefix b v), ?_⟩
  have hd := (carry_multiplier hb hu hv hw).1
  unfold D
  rw [Nat.cast_sub (by omega)]
  push_cast
  unfold t f at hh
  simp only [← prefix_eq hb] at hh
  exact (le_of_eq (congrArg abs (by ring))).trans hh

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.carry_multiplier
#print axioms RokickiConstant.MixedPower.carry_residual
