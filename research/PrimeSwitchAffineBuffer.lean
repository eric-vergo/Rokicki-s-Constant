/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAffineFloor
import research.external.PrimeSwitchDigits

/-! # A run of equal shifted bits forces agreement of one original prime pair -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template

private noncomputable def delta (y : ℝ) (h i : ℕ) : ℤ :=
  ⌊(2:ℝ)^(i+h)*y⌋ - ⌊(2:ℝ)^i*y⌋

private theorem digit_step (y : ℝ) (i : ℕ) :
    ⌊(2:ℝ)^(i+1)*y⌋ = 2 * ⌊(2:ℝ)^i*y⌋ + fractionalBit y i := by
  have h : ⌊(2:ℝ)^(i+1)*y⌋ / ((2:ℕ):ℤ) = ⌊(2:ℝ)^i*y⌋ := by
    rw [← Int.floor_div_natCast (n := 2),Nat.cast_ofNat,pow_succ]
    congr 1
    ring
  unfold fractionalBit
  omega

private theorem deltas {y : ℝ} {i L h : ℕ}
    (h₀ : ∀ j ∈ Ico i (i+L), fractionalBit y j = fractionalBit y (j+h)) :
    delta y h (i+L) = 2^L * delta y h i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h₁ := h₀ (i+L) (mem_Ico.mpr (by omega))
    have h₂ := ih fun j hj ↦ h₀ j (mem_Ico.mpr (by have := mem_Ico.mp hj; omega))
    rw [pow_succ',mul_assoc,← h₂,← add_assoc]
    unfold delta
    rw [show i+L+1+h = i+L+h+1 by omega,digit_step,digit_step,h₁]
    ring

private theorem delta_error (y : ℝ) (h i : ℕ) :
    |(2:ℝ)^i * (2^h-1) * y - delta y h i| < 1 := by
  rw [delta,Int.cast_sub,abs_lt]
  have h₁ := Int.floor_le ((2:ℝ)^i*y)
  have h₂ := Int.lt_floor_add_one ((2:ℝ)^i*y)
  have h₃ := Int.floor_le ((2:ℝ)^(i+h)*y)
  have h₄ := Int.lt_floor_add_one ((2:ℝ)^(i+h)*y)
  rw [pow_add] at h₃ h₄ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

private theorem scale_error {M : ℤ} {P L : ℕ} {z : ℝ}
    (ht : 2^(P+1)*M.natAbs < 2^L) (hz : |(2:ℝ)^L*z| < 1) :
    (2:ℝ)^P * |2*M*z| < 1 := by
  have h₁ : (2:ℝ)^(P+1)*|(M:ℝ)| < 2^L := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast ht
  have h₂ : (2:ℝ)^L*|z| < 1 := by rwa [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^L)] at hz
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_assoc,← mul_assoc,← pow_succ]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁.le (abs_nonneg z)) h₂

theorem bufferLaw_of_floor (hf : floorLaw) : bufferLaw := by
  intro y M u s t P h i L hrel hi ht he
  let j := M * delta y h i - 2^(i-t)*u
  let X := (2:ℝ)^(i+s+1)*rokickiConstant
  let z := (2:ℝ)^i*(2^h-1)*y - delta y h i
  have hz : |(2:ℝ)^L*z| < 1 := by
    have hx := delta_error y h (i+L)
    rw [deltas he,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add] at hx
    unfold z
    convert hx using 2
    ring
  have hu : (2:ℝ)^i * (u/2^t) = 2^(i-t)*u := by
    conv_lhs => rw [show i = i-t+t by omega,pow_add]
    field_simp
  have hX : (2:ℝ)^P*X-2*j-X = 2*M*z := by
    unfold X j z
    push_cast
    rw [pow_succ,pow_add]
    unfold relation at hrel
    linear_combination -2*(2:ℝ)^i*hrel - 2*hu
  have h₁ := hf X P j (by rw [hX]; exact scale_error ht hz)
  have h₂ : (2:ℝ)^P * X-2*j = (2:ℝ)^(i+s+P+1)*rokickiConstant + ((-2*j:ℤ):ℝ) := by
    unfold X
    push_cast
    rw [pow_succ,pow_succ,pow_add (2:ℝ) (i+s) P]
    ring
  rw [h₂,Int.floor_add_intCast] at h₁
  have h₃ (a : ℕ) : ⌊(2:ℝ)^(a+1)*rokickiConstant⌋ % 2 = (rokickiDigit a:ℤ) := by
    simpa only [Int.cast_zero,zero_div,sub_zero,fractionalBit] using
      dyadic_bit 0 (show 0 ≤ a from Nat.zero_le a)
  unfold X at h₁
  have hx := h₃ (i+s)
  have hy := h₃ (i+s+P)
  omega

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.bufferLaw_of_floor
