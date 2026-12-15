/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagSixth
import research.PrimeLagRepeated
import research.PrimeLagEnergy

/-! # Scales for the one-sided prime moment -/

open Finset Filter Topology Real
namespace RokickiConstant.MarkedMoments.Lag

theorem log_cutoff {n R : ℕ} (hn : 0 < n) (hr : 0 < R) (hu : R ≤ sixth n) :
    log R ≤ log n :=
  Real.log_le_log (by positivity) (by
    exact_mod_cast hu.trans ((sixth_le _).trans (cutoff_small hn)))

theorem mass_bound {n R : ℕ} (hn : 0 < n) (hr : 0 < R) (hu : R ≤ sixth n)
    (hl : 1 ≤ log n) :
    0 ≤ ramanujanMain R 1 0 ∧ ramanujanMain R 1 0 ≤ 2 * exp 2 * log n := by
  constructor
  · rw [ramanujanMain_zero]
    exact sum_nonneg fun _ _ ↦ by positivity
  refine (foldedMassLaw_proof.2.1 R 1).trans ((mul_le_mul_of_nonneg_left
    (harmonic_le_one_add_log R) (exp_pos 2).le).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (log_cutoff hn hr hu) (exp_pos 2).le,
    mul_le_mul_of_nonneg_left hl (exp_pos 2).le]

theorem scale_bound : ∀ᶠ n : ℕ in atTop,
    testScale (oddPrime n) (oddPrime (2*n)) * log n ≤ 2 := by
  filter_upwards [density_limit.eventually_le_const (by norm_num : (1:ℝ) < 2),
    eventually_gt_atTop 0] with n h hn
  unfold density mainScale at h
  rwa [interval_count,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)] at h

theorem width_range {n d B : ℕ} (hl : 257 ≤ log n) (hd : 0 < d)
    (hu : (d:ℝ) ≤ (log n)^B) :
    (lagWidth n d:ℝ) ≤ (log n)^(B*2+2) := by
  have hl' : 1 ≤ log n := by linarith
  refine (width_bounds hl' hd).2.trans ?_
  rw [pow_add,pow_mul]
  calc
    _ ≤ log n * ((log n)^B)^2 * log n := by gcongr
    _ = _ := by ring

theorem log_width (B : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ H : ℕ,
    (H:ℝ) ≤ (log n)^B → (1 + log H)^2 ≤ log n := by
  have ht : Tendsto (fun n : ℕ ↦ (log (log n))^2 / log n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_two,Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        log_top)
  have h := ht.const_mul ((1+(B:ℝ))^2)
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one,log_top.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp log_top).eventually_ge_atTop 1] with n he hl hl' H hH
  have hp := zero_lt_one.trans_le hl
  by_cases h₀ : H = 0
  · simpa [h₀] using hl
  have h₁ := Real.log_le_log (show 0 < (H:ℝ) by positivity) hH
  rw [Real.log_pow] at h₁
  rw [← mul_div_assoc,← mul_pow,div_le_iff₀ hp,one_mul] at he
  refine (pow_le_pow_left₀ (one_log_nonneg' H) ?_ 2).trans he
  change 1 ≤ log (log n) at hl'
  linarith only [hl',h₁]
where
  one_log_nonneg' (m : ℕ) : 0 ≤ 1 + log m := by
    rcases Nat.eq_zero_or_pos m with h|h
    · simp [h]
    exact add_nonneg zero_le_one (log_nonneg (by exact_mod_cast h))

theorem error_scales {W : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ W n)
    (hs : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (log n)^k * W n / n) atTop (𝓝 0)) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ H R : ℕ, (H:ℝ) ≤ (log n)^B → 0 < R → R ≤ sixth n →
      let c := testScale (oddPrime n) (oddPrime (2*n))
      (H:ℝ)^2 * (c^2 * ramanujanMain R 1 0 ^ 4 * (W n + 2*H*R^2)) ≤ n := by
  let K := 3*B+8
  have ht := (hs K).add ((log_power_ratio K (by norm_num : (0:ℝ)<2/3)).const_mul 2)
  simp only [mul_zero,add_zero] at ht
  filter_upwards [hp,ht.eventually_le_const zero_lt_one,eventually_gt_atTop 0,
    log_top.eventually_ge_atTop (2*exp 2),log_top.eventually_ge_atTop 1]
      with n hW he hn hl hl' H R hH hr hu c
  have h₀ := zero_lt_one.trans_le hl'
  have hG := (mass_bound hn hr hu hl').2.trans (show 2*exp 2*log n ≤ (log n)^2 by
    rw [sq]; gcongr)
  have hG' := (mass_bound hn hr hu hl').1
  have hc : 0 ≤ c := by unfold c testScale; positivity
  have hc' : c ≤ 1 := testScale_le ..
  have hR : (R:ℝ)^2 ≤ (n:ℝ)^((1:ℝ)/3) := by
    have hb := (Nat.pow_le_pow_left hu 2).trans (sixth_sq n)
    exact le_trans (by exact_mod_cast hb : (R:ℝ)^2 ≤ cutoff n) (Nat.floor_le (by positivity))
  have hV : W n ≤ (log n)^B * W n := le_mul_of_one_le_left hW (one_le_pow₀ hl')
  have h₁ : (W n + 2*H*R^2) ≤ (log n)^B * (W n + 2 * (n:ℝ)^((1:ℝ)/3)) := by
    rw [mul_add,← mul_assoc,mul_comm ((log n)^B) 2]
    exact add_le_add hV (by gcongr)
  have h₂ : (n:ℝ)^((1:ℝ)/3) * (n:ℝ)^((2:ℝ)/3) = n := by
    rw [← Real.rpow_add (by positivity : 0 < (n:ℝ)),show (1:ℝ)/3+2/3=1 by norm_num,
      Real.rpow_one]
  have he' : (log n)^K * (W n + 2*(n:ℝ)^((1:ℝ)/3)) ≤ n := by
    suffices ht : (log n)^K * (W n + 2*(n:ℝ)^((1:ℝ)/3)) / n ≤ 1 from
      ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp ht).trans_eq (one_mul _)
    refine le_trans ?_ he
    rw [mul_add,add_div]
    apply le_of_eq
    congr 1
    field_simp
    exact h₂
  refine le_trans ?_ he'
  calc
    _ ≤ ((log n)^B)^2 * ((1:ℝ)^2 * ((log n)^2)^4 *
        ((log n)^B * (W n + 2 * (n:ℝ)^((1:ℝ)/3)))) := by
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hH _)
            (mul_le_mul (by gcongr) h₁ (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      unfold K
      rw [pow_add,pow_mul]
      ring

end RokickiConstant.MarkedMoments.Lag
