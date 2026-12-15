/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.WideOrderTargets
import research.ProportionalDensity

/-! # Preserving the logarithmic gain from the prime-index scale -/

open Filter Real Topology
namespace RokickiConstant.MixedPower

private theorem index_upper :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * log (oddPrime n) ≤ 2 * oddPrime n := by
  have hp : Tendsto (fun x : ℕ ↦ (Nat.count Nat.Prime x : ℝ) * log x / x) atTop
      (𝓝 1) := by
    have h := PNT.tendsto_classCount_mul_log_div (q := 1) (a := 0) le_rfl (by decide) one_pos
    simpa [PNT.classCount, Nat.count_eq_card_filter_range, Nat.mod_one] using h
  filter_upwards [(hp.comp oddPrime_strictMono.tendsto_atTop).eventually_le_const
      (by norm_num : (1:ℝ) < 2)] with n h
  dsimp only [Function.comp_apply] at h
  rw [show Nat.count Nat.Prime (oddPrime n) = n+1 from
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _, Nat.cast_add, Nat.cast_one,
      div_le_iff₀ (by exact_mod_cast oddPrime_pos n)] at h
  linarith [log_nonneg (show (1:ℝ) ≤ oddPrime n by exact_mod_cast oddPrime_pos n)]

private theorem log_bound {X n t : ℝ} (hx : 1 < X) (hn : X / (2 * log X) ≤ n)
    (ht : 8 ≤ t) (hu : n * log 2 ≤ t) : log X ≤ 4 * log t := by
  have hl := log_pos hx
  have h₂ : 1/2 ≤ log (2:ℝ) := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hn₀ : 0 ≤ n := (show 0 ≤ X / (2 * log X) by positivity).trans hn
  have h₃ : n ≤ 2*t := by nlinarith
  have hs := log_le_rpow_div (by linarith : 0 ≤ X) (by norm_num : (0:ℝ) < 1/2)
  rw [← sqrt_eq_rpow] at hs
  rw [div_le_iff₀ (by positivity)] at hn
  have hq : √X ≤ 4*n := by
    apply le_of_mul_le_mul_right _ (show 0 < √X by positivity)
    rw [mul_self_sqrt (by linarith)]
    nlinarith
  have hr : √X ≤ t^2 := by nlinarith
  have hh := log_le_log (show 0 < √X by positivity) hr
  rw [log_sqrt (by linarith), log_pow] at hh
  norm_num at hh
  linarith

/-- Translate the prime-index inequality to log-denominator scale for comparable depths. -/
theorem order_scale :
    ∀ᶠ n : ℕ in atTop, ∀ t C P : ℝ, 8 ≤ t → 0 < C → 0 < P →
      n * log 2 ≤ t → t ≤ 2 * n →
      (oddPrime n : ℝ) ^ (1/6 : ℝ) ≤ C * log (oddPrime n) ^ 8 * P →
      t ^ (1/6 : ℝ) ≤ 4 * C * 4^8 * log t ^ (47/6 : ℝ) * P := by
  filter_upwards [index_upper, Stammer.proportional_index_lower] with n hi hn t C P ht hC hp hu hv hs
  let X := (oddPrime n : ℝ)
  have hx : 1 < X := by unfold X; exact_mod_cast (prime_oddPrime n).one_lt
  have hl := log_pos hx
  have ht₀ : 0 < t := by linarith
  have h₁ := log_bound hx hn ht hu
  have h₂ : t * log X ≤ 4 * X := by
    change (n:ℝ) * log X ≤ 2 * X at hi
    nlinarith
  have h₃ : t ^ (1/6 : ℝ) * log X ^ (1/6 : ℝ) ≤ 4 * X ^ (1/6 : ℝ) := by
    rw [← mul_rpow ht₀.le hl.le]
    refine (rpow_le_rpow (by positivity) h₂ (by norm_num : (0:ℝ) ≤ 1/6)).trans ?_
    rw [mul_rpow (by norm_num) (by linarith)]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 4) (by norm_num)) (by positivity)
  have h₄ : log X ^ (47/6 : ℝ) ≤ 4^8 * log t ^ (47/6 : ℝ) := by
    refine (rpow_le_rpow hl.le h₁ (by norm_num : (0:ℝ) ≤ 47/6)).trans ?_
    have ht' : 0 ≤ log t := log_nonneg (by linarith)
    rw [mul_rpow (by norm_num) ht']
    exact mul_le_mul_of_nonneg_right (by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < log X ^ (1/6 : ℝ) by positivity)
  refine h₃.trans ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  change 4 * (C * log X ^ 8 * P) ≤ _
  rw [show log X ^ 8 = log X ^ (47/6 : ℝ) * log X ^ (1/6 : ℝ) by
    rw [← rpow_add hl, ← rpow_natCast]; norm_num]
  linarith only [mul_le_mul_of_nonneg_right h₄
    (show 0 ≤ 4*C*P * log X ^ (1/6 : ℝ) by positivity)]

end RokickiConstant.MixedPower
