/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandRaw

/-! # Any fixed power of the logarithm of a short width is admissible -/

open Real Filter Topology
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem short_log (A k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 1 ≤ H → (H:ℝ) ≤ (log n)^A →
      M*(1+log H)^k ≤ log n := by
  have ht : Tendsto (fun n : ℕ ↦ (log (log n))^k / log n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast,Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        log_top)
  have h := ht.const_mul (M*(1+(A:ℝ))^k)
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one,log_top.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp log_top).eventually_ge_atTop 1] with n he hl hl' H hH hh
  have hp := zero_lt_one.trans_le hl
  have h₁ := Real.log_le_log (show 0 < (H:ℝ) by positivity) hh
  rw [Real.log_pow] at h₁
  rw [← mul_div_assoc,div_le_iff₀ hp,one_mul,mul_assoc,← mul_pow] at he
  have h₂ : 0 ≤ log H := log_nonneg (by exact_mod_cast hH)
  change 1 ≤ log (log n) at hl'
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hl',h₁]) _) hM) he

private theorem normalize {H L y v : ℝ} (hh : 0 ≤ H) (hl : 1 ≤ L)
    (hy : 0 ≤ y) (hu : y ≤ L) (hv : 0 ≤ v) (ht : v ≤ L) :
    H*y^3 + H^2*y^2 + H^2*(1+y)*v ≤ 4 * (L^2 * (H+L)^2) := by
  have h₀ := zero_le_one.trans hl
  have hp := le_add_of_nonneg_right (a := H) h₀
  have hq : L ≤ H+L := le_add_of_nonneg_left hh
  have h₁ : H*y^3 ≤ L^2 * (H+L)^2 := by
    rw [pow_succ]
    refine le_trans (b := (H+L) * (L^2 * (H+L))) ?_ (by ring_nf; exact le_rfl)
    exact mul_le_mul hp (mul_le_mul (pow_le_pow_left₀ hy hu _) (hu.trans hq) hy
      (sq_nonneg _)) (by positivity) (by positivity)
  have h₂ : H^2*y^2 ≤ (H+L)^2 * L^2 := by gcongr
  have h₃ : H^2*(1+y)*v ≤ (H+L)^2*(2*L)*L := by
    have : 1+y ≤ 2*L := by linarith
    gcongr
  linarith only [h₁,h₂,h₃]

theorem short_anchor (A : ℕ) (C : ℝ) (hC : 0 < C) (k : ℕ)
    (he : ∀ y H : ℕ, 2 ≤ y → 2 ≤ H →
      |total (Finset.Ioc 0 H) (signedAnchor y)| ≤ C *
        (H * (log y)^3 + (H:ℝ)^2 * (log y)^2 + (H:ℝ)^2 * (1 + log y) * (log H)^k)) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 2 ≤ H → (H:ℝ) ≤ (log n)^A →
      total (Finset.Ioc 0 H) (signedAnchor (depth n)) ≤
        C * (4 * ((log n)^2 * (H+log n)^2)) := by
  filter_upwards [short_log A k zero_le_one,depthLaw_proof,log_top.eventually_ge_atTop 1]
    with n h hy hl H hh hH
  have h₁ : 1 ≤ H := by omega
  have h₂ : 0 ≤ log H := log_nonneg (by exact_mod_cast h₁)
  have h₃ : (log H)^k ≤ log n :=
    (pow_le_pow_left₀ h₂ (le_add_of_nonneg_left zero_le_one) k).trans
      (by simpa only [one_mul] using h H h₁ hH)
  exact (le_abs_self _).trans ((he _ H hy.1 hh).trans (mul_le_mul_of_nonneg_left
    (normalize (Nat.cast_nonneg _) hl
      ((div_nonneg (zero_le_one.trans hl) (by norm_num)).trans hy.2.2.1) hy.2.2.2
      (pow_nonneg h₂ _) h₃) hC.le))

end RokickiConstant.MarkedMoments.Lag.Band
