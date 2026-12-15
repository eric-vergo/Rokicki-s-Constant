/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMultipleTargets

/-! # The two error contributions of a multiple of a quadratic approximant -/

open Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower

/-- Cover the geometric residual and the rescaled rational error by the same
power of two. The lower bound on D compares J with the original height. -/
theorem multiple_height {δ : ℝ} {J b D : ℕ} (hδ : 0 < δ) (hq : δ ≤ 1/16)
    (hJ : 2 ≤ δ*J) (hb : 0 < b) (hD : 0 < D) (hsize : (b:ℝ) ≤ (D:ℝ)^((1:ℝ)+δ))
    (hres : |(b:ℝ)*D - 2^J| ≤ (2:ℝ)^(δ*J)) :
    ∃ R : ℕ, (R:ℝ) ≤ 2*δ*J ∧ R < J ∧ (2:ℝ)^(J-1) ≤ (D:ℝ)^3 ∧
      |(b:ℝ)*D - 2^J| ≤ 2^R ∧ (b:ℝ)/D ≤ 2^R := by
  let R := ⌊2*δ*J⌋₊
  have hr : (R:ℝ) ≤ 2*δ*J := Nat.floor_le (by positivity)
  have hr' : δ*((J:ℝ)+1) ≤ R := by
    have h : 2*δ*J < (R:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,hJ,hq]
  have hJ' : 0 < J := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hJ
  have hl : R < J := by
    exact_mod_cast (show (R:ℝ) < J by
      linarith only [hr,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg J),
        show 0 < (J:ℝ) by positivity])
  have he : |(b:ℝ)*D - 2^J| ≤ 2^R := by
    refine hres.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hr',hδ])
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hu : (D:ℝ) ≤ 2^(J+1) := by
    have h₀ : (D:ℝ) ≤ b*D :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast hb)
    have hh : (2:ℝ)^R ≤ 2^J := pow_le_pow_right₀ (by norm_num) hl.le
    rw [pow_succ]
    linarith only [h₀,hh,(abs_le.mp he).2]
  refine ⟨R,hr,hl,?_,he,?_⟩
  · have hh : (2:ℝ)^R ≤ 2^(J-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h₁ : (2:ℝ)^J = 2^(J-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have h₂ : (b:ℝ) ≤ (D:ℝ)^2 := hsize.trans (by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hd (by linarith))
    rw [pow_succ]
    linarith only [hh,h₁,(abs_le.mp he).1,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg D)]
  · have hv : (D:ℝ)^δ ≤ 2^R := by
      refine (Real.rpow_le_rpow (by positivity) hu hδ.le).trans ?_
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith only [hr']
    rw [Real.rpow_one_add' (by positivity) (by positivity)] at hsize
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact hsize.trans (mul_le_mul_of_nonneg_left hv (by positivity))

/-- Multiplication by b is followed by division by 2^J. -/
theorem multiple_close {a : ℤ} {D J b R : ℕ} (hD : 0 < D) (hr : R < J)
    (he : |(b:ℝ)*D - 2^J| ≤ 2^R) (hb : (b:ℝ)/D ≤ 2^R)
    (ha : |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2) :
    |rokickiConstant - ((b*a:ℤ):ℝ)/2^J| ≤ 4/2^(J-R) := by
  have hv : |((b:ℝ)*D)*(rokickiConstant - a/D)| ≤ 2^R := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)*D)]
    refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans (le_trans ?_ hb)
    exact le_of_eq (by field_simp)
  have hu : |((2:ℝ)^J - b*D)*rokickiConstant| ≤ 2^R := by
    rw [abs_mul,abs_of_nonneg rokickiConstant_mem_Icc.1,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) rokickiConstant_mem_Icc.2).trans he
  have hsum := (abs_add_le _ _).trans (add_le_add hv hu)
  have hz : (b:ℝ)*D*(rokickiConstant-a/D)+(2^J-b*D)*rokickiConstant =
      2^J*(rokickiConstant-((b*a:ℤ):ℝ)/2^J) := by
    push_cast
    field_simp
    ring
  rw [hz,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^J)] at hsum
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^J by positivity)
  refine hsum.trans ?_
  rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hr.le]
  field_simp
  linarith only [show (0:ℝ) ≤ 2^R by positivity]

end RokickiConstant.MarkedMoments.Lag.NearPower

#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.multiple_height
#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.multiple_close
