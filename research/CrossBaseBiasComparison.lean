/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasPrimeDecoding

/-! # Comparing binary and single-value bias gaps after a prime prefix -/

open Filter Real

namespace RokickiConstant.CrossBase

/-- For all sufficiently late first differences, the sparse perturbation costs at
most one half of the binary separation, uniformly over all binary candidates. -/
theorem eventually_bias_gap_comparable {b : ℕ} (hb : 3 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ → ℕ, (∀ j, d j ≤ 1) →
      (∀ j < m, d j = rokickiDigit j) → d m ≠ rokickiDigit m →
      |binaryTail d 0-rokickiConstant| ≤ |streamBias b d-distinctFailureBias b| ∧
      |streamBias b d-distinctFailureBias b| ≤ 6*|binaryTail d 0-rokickiConstant| := by
  let s := (1/2 : ℝ)^((1:ℝ)+1/2)
  have hs : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := by linarith
  have hbs : 1/(b:ℝ) < s := by
    apply (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) hb').trans_lt
    have H : s^2=1/8 := by dsimp [s]; rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
    nlinarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp (prime_dyadic_lower (1/2) (by norm_num))
  filter_upwards [eventually_ge_atTop K,
    (isLittleO_pow_pow_of_lt_left (by positivity) hbs).bound (show 0<s/(b:ℝ) by positivity)] with m hm hr
  intro d hd hp hn
  obtain ⟨a,ha⟩ := dyadic_between_first_difference hd hp hn
  have hg := (hK (m+1) (by omega) a).trans_le ha
  rw [Real.rpow_mul_natCast (by norm_num)] at hg
  change s^(m+1) < _ at hg
  have hy := sparse_prefix_error (by omega : 2 ≤ b) hd rokickiDigit_le_one hp
  rw [show expansionTail b rokickiDigit 0 = rokickiConstantBase b from expansionTail_zero] at hy
  simp only [Real.norm_eq_abs,abs_pow,abs_of_nonneg (by positivity : 0≤1/(b:ℝ)),
    abs_of_nonneg hs.le] at hr
  let x := binaryTail d 0-rokickiConstant
  let y := (b:ℝ)/2*(expansionTail b d 0-rokickiConstantBase b)
  have hY : |y| ≤ |x|/2 := by
    dsimp only [y,x]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)/2)]
    calc
      _ ≤ (b:ℝ)/2*(s/b*s^m) := mul_le_mul_of_nonneg_left (hy.trans hr) (by positivity)
      _ = s^(m+1)/2 := by rw [pow_succ]; field_simp
      _ ≤ _ := by linarith
  let c := 2*((b:ℝ)-1)/(b-2:ℝ)
  have hc : 2 ≤ c := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hc' : c ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he : streamBias b d-distinctFailureBias b = c*(x-y) := by
    unfold streamBias distinctFailureBias; dsimp only [x,y,c]; ring
  rw [he,abs_mul,abs_of_nonneg (by linarith : 0≤c)]
  change |x| ≤ c*|x-y| ∧ c*|x-y| ≤ 6*|x|
  have hx := abs_add_le (x-y) y
  rw [sub_add_cancel] at hx
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (x-y))]
  · nlinarith [mul_le_mul_of_nonneg_right hc' (abs_nonneg (x-y)), abs_sub x y]

end RokickiConstant.CrossBase
