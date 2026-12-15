/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCycleWeightTargets
import research.PrimeLagScale

/-! # Summing disjoint dyadic shells without losing the leading coefficient -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

private theorem prefix_add (N d a : ℕ) :
    prefixCount (N/2) d a + lagCount (N/2) d a ≤ prefixCount N d a := by
  let P (i : ℕ) := rokickiDigit i = a ∧ rokickiDigit (i+d) = a
  let S := (range (N/2-d)).filter P
  let T := (Ico (N/2) (2*(N/2)-d)).filter P
  have hd : Disjoint S T := by
    rw [disjoint_left]
    intro i hi ht
    have := mem_range.mp (mem_filter.mp hi).1
    have := mem_Ico.mp (mem_filter.mp ht).1
    omega
  change S.card + T.card ≤ ((range (N-d)).filter P).card
  rw [← card_union_of_disjoint hd]
  refine card_le_card (union_subset ?_ ?_)
  · exact filter_subset_filter P (range_mono (by omega))
  exact filter_subset_filter P fun i hi ↦ mem_range.mpr (by have := mem_Ico.mp hi; omega)

private theorem weight_add (N d e i j : ℕ) :
    weight prefixCount (N/2) d e i j + weight lagCount (N/2) d e i j ≤
      weight prefixCount N d e i j := by
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (prefix_add N d i)
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (prefix_add N e j)
  push_cast at h₁ h₂
  unfold weight
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) e),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) d)]

private theorem half_top : Tendsto (fun N : ℕ ↦ N/2) atTop atTop := by
  refine tendsto_atTop.2 fun k ↦ ?_
  filter_upwards [eventually_ge_atTop (2*k)] with n hn
  omega

private theorem half_scale (A : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop, (log N)^A ≤ (log ((N/2:ℕ):ℝ))^(2*A) := by
  filter_upwards [half_top.eventually (log_top.eventually_ge_atTop 3),
    eventually_ge_atTop 2] with N hl hn
  let n := N/2
  have hp : 0 < n := by unfold n; omega
  have h₀ : 0 < (N:ℝ) := by positivity
  have h₁ := Real.log_le_log h₀ (show (N:ℝ) ≤ 3*n by exact_mod_cast (show N ≤ 3*n by
    unfold n; omega))
  rw [Real.log_mul (by norm_num) (by positivity)] at h₁
  change 3 ≤ log n at hl
  change _ ≤ (log n)^(2*A)
  rw [Real.rpow_mul (by linarith : 0 ≤ log n),Real.rpow_two]
  refine Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) ?_ ha
  nlinarith only [hl,h₁,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

private theorem gain {a b c : ℝ} (h : 2*c < a+b) (hp : 0 ≤ a+b)
    (h₁ : weighted prefixCount a) (h₂ : weighted lagCount b) : weighted prefixCount c := by
  intro A ha
  filter_upwards [half_top.eventually (h₁ (2*A) (by positivity)),
    half_top.eventually (h₂ (2*A) (by positivity)),half_scale A ha,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((a+b)/(a+b-2*c))]
    with N hx hy hl hn d e hd he hd' he' ho i j hi hj
  have h₃ : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (show N ≤ 2*(N/2)+1 by omega)
  have h₄ : c * N ≤ (a+b) * ((N/2:ℕ):ℝ) := by
    have hq := (div_le_iff₀ (by linarith only [h] : 0 < a+b-2*c)).mp hn
    linarith only [hq,mul_le_mul_of_nonneg_left h₃ hp]
  have h₅ := hx d e hd he (hd'.trans hl) (he'.trans hl) ho i j hi hj
  have h₆ := hy d e hd he (hd'.trans hl) (he'.trans hl) ho i j hi hj
  refine le_trans ?_ ((add_le_add h₅ h₆).trans (weight_add N d e i j))
  linarith only [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) (Nat.gcd d e))]

theorem prefix_of_shell {b c : ℝ} (hb : 0 < b) (hc : c < b) (h : weighted lagCount b) :
    weighted prefixCount c := by
  have hk (k : ℕ) : weighted prefixCount (b*(1-(2/3:ℝ)^k)) := by
    induction k with
    | zero =>
      intro A ha
      filter_upwards with n d e hd he hd' he' ho i j hi hj
      rw [pow_zero,sub_self,mul_zero,zero_mul,zero_mul]
      unfold weight
      positivity
    | succ k ih =>
      refine gain ?_ ?_ ih h
      · rw [pow_succ]
        linarith only [show 0 < b * (2/3:ℝ)^k by positivity]
      · have hu : 0 ≤ 1-(2/3:ℝ)^k :=
          sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
        positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num)
  obtain ⟨k,hk'⟩ := (ht.eventually_le_const (div_pos (sub_pos.mpr hc) hb)).exists
  have he : c ≤ b * (1-(2/3:ℝ)^k) := by
    linarith only [(le_div_iff₀ hb).mp hk']
  intro A ha
  filter_upwards [hk k A ha] with n hn d e hd he' h₁ h₂ ho i j hi hj
  refine le_trans ?_ (hn d e hd he' h₁ h₂ ho i j hi hj)
  gcongr

end RokickiConstant.MarkedMoments.Lag.Cycle
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.prefix_of_shell
