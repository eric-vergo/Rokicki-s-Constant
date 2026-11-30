/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.GridApproximation

/-! # Separation of quadratic-quality dyadic denominators -/

namespace RokickiConstant.Stammer

/-- Two distinct positive dyadic depths admitting quadratic accuracy in lowest terms must
be separated by at least a doubling of the first depth. -/
theorem twice_depth_le_of_quadratic_dyadics {x : ℝ} {u v : ℕ} (huv : u<v)
    {a b : ℤ} (hb : Odd b) (ha : |x-a/(2:ℝ)^u| ≤ 1/((2:ℝ)^u)^2)
    (hb' : |x-b/(2:ℝ)^v| ≤ 1/((2:ℝ)^v)^2) : 2*u ≤ v := by
  by_contra! hsmall
  let m := v-u
  have hv : v = u+m := by dsimp [m]; omega
  have hm : 0 < m := by dsimp [m]; omega
  have hne : a*(2:ℤ)^m ≠ b := by
    obtain ⟨k,hk⟩ := hb
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hj,pow_succ,← mul_assoc,hk]
    omega
  have hsep : (1:ℝ) ≤ |(a:ℝ)*2^m-b| := by
    exact_mod_cast (show (1:ℤ) ≤ |a*2^m-b| by
      have := abs_pos.mpr (sub_ne_zero.mpr hne)
      omega)
  have htri := abs_sub_le ((a:ℝ)/2^u) x ((b:ℝ)/2^v)
  rw [abs_sub_comm _ x] at htri
  have hdiff : ((a:ℝ)/2^u-b/2^v)*2^v = a*2^m-b := by
    rw [hv,pow_add]
    field_simp
  rw [← hdiff,abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^v)] at hsep
  have hle := hsep.trans (mul_le_mul_of_nonneg_right (htri.trans (add_le_add ha hb')) (by positivity))
  have hpow : 2*(2:ℝ)^v ≤ ((2:ℝ)^u)^2 := by
    rw [← pow_mul,← pow_succ',Nat.mul_comm u 2]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₁ : (1/((2:ℝ)^u)^2)*2^v ≤ 1/2 := by
    rw [one_div_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hv2 : (2:ℝ)<2^v := by
    simpa using pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) (show 1<v by omega)
  have h₂ : (1/((2:ℝ)^v)^2)*2^v < 1/2 := by
    rw [one_div_mul_eq_div]
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith [mul_pos (pow_pos (by norm_num : (0:ℝ)<2) v) (sub_pos.mpr hv2)]
  rw [add_mul] at hle
  linarith

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.twice_depth_le_of_quadratic_dyadics
