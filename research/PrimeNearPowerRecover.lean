/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeNearPowerCharge

/-! # Exact recovery from a later change in the binary expansion -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower
open Template

private theorem scale_error {D : ℕ} {y : ℝ} {b : ℤ} (hD : 0 < D)
    (h : |y - b/(D:ℝ)| ≤ 1/(D:ℝ)) : |(D:ℝ)*y - b| ≤ 1 := by
  have hp : (0:ℝ) < D := by positivity
  rw [show (D:ℝ)*y - b = (y-b/(D:ℝ))*D by field_simp,abs_mul,abs_of_pos hp]
  exact (le_div_iff₀ hp).mp h

theorem round_close {D J L : ℕ} {a k : ℤ} {x : ℝ} (hn : near D J L) (hx : |x| ≤ 1)
    (ha : |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)) (hk : |x - k/(D:ℝ)| ≤ 1/(D:ℝ)) :
    |rokickiConstant - x - ((a-k:ℤ):ℝ)/2^J| ≤ 4/2^L := by
  obtain ⟨hD,hL,hd⟩ := hn
  have hr : |rokickiConstant-x| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg rokickiConstant_mem_Icc.1]
    linarith only [hx,rokickiConstant_mem_Icc.2]
  have he : (2:ℝ)^J * (rokickiConstant - x - ((a-k:ℤ):ℝ)/2^J) =
      (D*rokickiConstant-a) - (D*x-k) + (2^J-D)*(rokickiConstant-x) := by
    push_cast
    rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^J by positivity)
  nth_rw 1 [← abs_of_pos (by positivity : 0 < (2:ℝ)^J)]
  rw [← abs_mul,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_sub_comm ((2:ℝ)^J) D]
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (scale_error hD ha) (scale_error hD hk)))
    (mul_le_mul hd hr (abs_nonneg _) (by positivity))).trans ?_
  rw [show (2:ℝ)^J = 2^(J-L)*2^L by rw [← pow_add,Nat.sub_add_cancel hL],
    mul_assoc,mul_div_cancel₀ _ (by positivity)]
  linarith only [one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) (n := J-L)]

/-- An integer boundary at the earlier scale would be an integer boundary
at the later change, where the error is still strictly below a quarter. -/
theorem safe_floor {y z : ℝ} {i j L : ℕ} (hi : i ≤ j) (hj : j+5 ≤ L)
    (h : fractionalBit y j ≠ fractionalBit y (j+1)) (he : |y-z| ≤ 4/2^L) :
    (⌊(2:ℝ)^i*y⌋:ℝ) < 2^i*z ∧ (2:ℝ)^i*z < ⌊(2:ℝ)^i*y⌋+1 := by
  have gap (K : ℤ) : |(2:ℝ)^i*y - 2^i*z| < |(2:ℝ)^i*y - K| := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)^(j-i) by positivity)
    have hr := change_clear h ((2:ℤ)^(j-i)*K)
    push_cast at hr
    have hp : (2:ℝ)^(j-i)*2^i = 2^j := by rw [← pow_add,Nat.sub_add_cancel hi]
    rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^(j-i)),← abs_mul,← abs_mul,mul_sub,
      mul_sub,← mul_assoc,← mul_assoc,hp,← mul_sub,abs_mul,
      abs_of_pos (by positivity : 0 < (2:ℝ)^j)]
    refine lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity)) ?_) hr
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    have hl : (2:ℝ)^(j+5) ≤ 2^L := pow_le_pow_right₀ (by norm_num) hj
    rw [pow_add] at hl
    linarith only [hl,show 0 < (2:ℝ)^j by positivity]
  have h₁ := gap ⌊(2:ℝ)^i*y⌋
  have h₂ := gap (⌊(2:ℝ)^i*y⌋+1)
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at h₁
  push_cast at h₂
  rw [abs_of_nonpos (sub_nonpos.mpr (Int.lt_floor_add_one _).le)] at h₂
  exact ⟨by linarith only [(abs_lt.mp h₁).2],by linarith only [(abs_lt.mp h₂).1]⟩

private theorem digit_eq (B : ℤ) {J i : ℕ} (hi : i < J) :
    (digit B J i : ℤ) = fractionalBit (B.natAbs/(2:ℝ)^J) i := by
  have he : (2:ℝ)^(i+1)*(B.natAbs/2^J) = (B.natAbs:ℝ)/((2^(J-(i+1)):ℕ):ℝ) := by
    push_cast
    rw [show (2:ℝ)^J = 2^(i+1)*2^(J-(i+1)) by rw [← pow_add,Nat.add_sub_of_le hi]]
    field_simp
  rw [fractionalBit,he,← Int.natCast_floor_eq_floor (by positivity),Nat.floor_div_natCast,
    Nat.floor_natCast,digit,Int.natCast_mod,Nat.cast_ofNat]

theorem recover {y : ℝ} {B : ℤ} {J i j L : ℕ} (hi : i < j) (hj : j+5 ≤ L) (hL : L ≤ J)
    (h : fractionalBit y j ≠ fractionalBit y (j+1)) (he : |y - B/(2:ℝ)^J| ≤ 4/2^L)
    (hd : fractionalBit y i = rokickiDigit i) :
    fractionalBit (B/(2:ℝ)^J) i = fractionalBit y i ∧
      digit B J i = if B < 0 then 1 - rokickiDigit i else rokickiDigit i := by
  have hz := safe_floor (i := i+1) hi hj h he
  have hp : fractionalBit (B/(2:ℝ)^J) i = fractionalBit y i := by
    unfold fractionalBit
    rw [Int.floor_eq_iff.mpr ⟨hz.1.le,hz.2⟩]
  refine ⟨hp,?_⟩
  have hmag := digit_eq B (J := J) (i := i) (by omega)
  rw [← Int.cast_natCast (R := ℝ) B.natAbs,Int.natCast_natAbs] at hmag
  split
  next hb =>
    rw [abs_of_neg hb,Int.cast_neg,neg_div,fractionalBit,mul_neg] at hmag
    have hf : ⌊-((2:ℝ)^(i+1)*(B/(2:ℝ)^J))⌋ = -⌊(2:ℝ)^(i+1)*y⌋-1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith only [hz.1,hz.2]
    unfold fractionalBit at hd
    rw [hf] at hmag
    omega
  next hb =>
    rw [abs_of_nonneg (not_lt.mp hb),hp,hd] at hmag
    exact_mod_cast hmag

end RokickiConstant.MarkedMoments.Lag.NearPower

#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.round_close
#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.recover
