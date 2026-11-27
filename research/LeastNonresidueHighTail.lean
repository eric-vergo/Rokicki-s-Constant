/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LeastNonresiduePointwise
import research.LeastNonresidueSieveRange

/-! # Negligible first moment beyond the ninth root of the cutoff -/

open Finset Real Filter
open scoped Topology
namespace RokickiConstant.LeastNonresidueSieve

/-- The sum over odd prime moduli below X whose least nonresidue exceeds y. -/
noncomputable def tailSum (X y : ℕ) : ℝ :=
  ∑ p ∈ exceptional X y, (leastNonresidue p : ℝ)

private theorem pointwise_rpow {p : ℕ} (h : leastNonresidue p ^ 100 ≤ p ^ 33) :
    (leastNonresidue p : ℝ) ≤ (p : ℝ) ^ (33/100 : ℝ) := by
  have h' : (leastNonresidue p : ℝ)^100 ≤ (p : ℝ)^33 := by exact_mod_cast h
  have h₁ := Real.rpow_le_rpow (by positivity) h' (show (0:ℝ) ≤ 1/100 by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul (by positivity)] at h₁
  norm_num at h₁
  exact h₁

private theorem high_range_bound : ∀ᶠ m : ℕ in atTop, ∀ X : ℕ,
    m^9 ≤ X → X < (m+1)^9 →
    tailSum X m * log X / X ≤ (18 * 8 * (512*6*8^3 + 1) : ℝ) *
      ((log m)^4 / (m:ℝ)^(3/100:ℝ)) := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp eventually_leastNonresidue_pow_le
  have hlog : Tendsto (fun m : ℕ ↦ Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_exceptional_card_le 3,eventually_ge_atTop P,
    eventually_ge_atTop 2,hlog.eventually_ge_atTop 1] with m hc hmP hm hl X hxlo hxhi
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0:ℝ) < m := lt_of_lt_of_le zero_lt_one hm'
  have hX : (X:ℝ) ≤ (2*(m:ℝ))^9 := by
    exact_mod_cast hxhi.le.trans (Nat.pow_le_pow_left (by omega : m+1 ≤ 2*m) 9)
  have hXlo : (m:ℝ)^9 ≤ X := by exact_mod_cast hxlo
  have hX0 : 0 < (X:ℝ) := (pow_pos hm0 9).trans_le hXlo
  have hX1 : 1 ≤ (X:ℝ) := (one_le_pow₀ hm').trans hXlo
  have hlg : log X ≤ 18*log m := by
    have a := log_le_log hX0 hX
    rw [log_pow,log_mul (by norm_num) hm0.ne'] at a
    have := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at a
    linarith
  have hl0 : 0 ≤ log m := by linarith
  have hu (p : ℕ) (hp : p ∈ exceptional X m) :
      (leastNonresidue p : ℝ) ≤ 8*(m:ℝ)^(297/100:ℝ) := by
    obtain ⟨hpX,hprime,hodd,hpm⟩ := mem_filter.mp hp
    let : Fact p.Prime := ⟨hprime⟩
    have hpp := leastNonresidue_lt (p := p) (by omega)
    have hpX' : (p:ℝ) ≤ X := by exact_mod_cast (mem_range.mp hpX).le
    have H := (pointwise_rpow (hP p (by omega) hprime)).trans
      (Real.rpow_le_rpow (by positivity) (hpX'.trans hX) (by norm_num))
    rw [← Real.rpow_natCast_mul (by positivity),show ((9:ℕ):ℝ)*(33/100) = 297/100 by norm_num,
      Real.mul_rpow (by norm_num) hm0.le] at H
    apply H.trans (mul_le_mul_of_nonneg_right _ (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (297/100:ℝ) ≤ 3)).trans (by norm_num)
  have hcnt : ((exceptional X m).card : ℝ) ≤
      (512*6*8^3+1)*(m:ℝ)^6*(log m)^3 := by
    apply (hc X).trans
    norm_num [Nat.factorial]
    have h₁ := mul_le_mul_of_nonneg_right hX
      (show (0:ℝ) ≤ 6*(8*log m/m)^3 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 3)) (pow_nonneg hm0.le 6)
    calc
      _ ≤ (2*(m:ℝ))^9*(6*(8*log m/m)^3) + m^6 := by linarith only [h₁]
      _ = (512*6*8^3)*(m:ℝ)^6*(log m)^3 + m^6 := by field_simp; ring
      _ ≤ _ := by nlinarith only [h₂]
  have hsum : tailSum X m ≤ ((exceptional X m).card : ℝ) * (8*(m:ℝ)^(297/100:ℝ)) := by
    simpa [tailSum] using sum_le_sum (s := exceptional X m) hu
  have hmexp : (m:ℝ)^(297/100:ℝ) * m^6 * m^(3/100:ℝ) = (m:ℝ)^9 := by
    rw [mul_right_comm, ← Real.rpow_add hm0, show (297/100:ℝ) + 3/100 = 3 by norm_num]
    norm_num
    ring
  apply (div_le_iff₀ hX0).2
  calc
    _ ≤ ((512*6*8^3+1)*(m:ℝ)^6*(log m)^3)*(8*(m:ℝ)^(297/100:ℝ))*(18*log m) := by
      apply mul_le_mul (hsum.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))) hlg
        (log_nonneg hX1) (by positivity)
    _ = (18*8*(512*6*8^3+1):ℝ)*((log m)^4 / (m:ℝ)^(3/100:ℝ))*m^9 := by
      conv_rhs => rw [← hmexp]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hXlo (by positivity)

/-- The first moment of the moduli whose least nonresidue exceeds the integer
ninth root of X is o(X/log X), without an analytic assumption. -/
theorem tendsto_high_tail : Tendsto
    (fun X : ℕ ↦ tailSum X (Nat.nthRoot 9 X) * log X / X) atTop (𝓝 0) := by
  let m := Nat.nthRoot 9
  have hm : Tendsto m atTop atTop := tendsto_atTop.mpr fun b ↦ by
    filter_upwards [eventually_ge_atTop (b^9)] with X hX
    exact (Nat.le_nthRoot_iff (by decide : 9 ≠ 0)).2 hX
  have hlog : Tendsto (fun y : ℝ ↦ (log y)^4 / y^(3/100:ℝ)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ) < 3/100)).tendsto_div_nhds_zero
  have high := (hlog.comp (tendsto_natCast_atTop_atTop.comp hm)).const_mul
    (18*8*(512*6*8^3+1):ℝ)
  rw [mul_zero] at high
  refine squeeze_zero' ?_ ?_ high
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have ht : 0 ≤ tailSum X (Nat.nthRoot 9 X) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    exact div_nonneg (mul_nonneg ht (log_nonneg (by exact_mod_cast hX))) (Nat.cast_nonneg _)
  · filter_upwards [hm.eventually high_range_bound] with X hX
    exact hX X (Nat.pow_nthRoot_le (.inl (by decide))) (Nat.lt_pow_nthRoot_add_one (by decide) X)

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.tendsto_high_tail
