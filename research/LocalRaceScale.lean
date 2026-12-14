/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LocalRaceCost
import research.RaceGuard

/-! # Applying one modulus of the same projection estimate -/

open Real Filter Finset Topology
namespace RokickiConstant.MarkedMoments

private theorem primeCount_lower {n R Y Z : ℕ} {θ E : ℝ}
    (hn : 0 < n) (hr : 0 < R) (hrn : R ≤ n) (hθ : 0 < θ)
    (hl : 12 / θ * log n ≤ E) (hd : θ/2 < mainScale n Y Z * log R) :
    6 * (n : ℝ) ≤ (intervalPrimes Y Z).card * E := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ log R := log_nonneg (by exact_mod_cast hr)
  have hh : mainScale n Y Z * n ≤ (intervalPrimes Y Z).card := by
    rw [mainScale, div_mul_cancel₀ _ hn'.ne']
    exact mul_le_of_le_one_left (by positivity) (testScale_le _ _)
  calc
    _ = 12 / θ * (θ/2 * n) := by field_simp; ring
    _ ≤ 12 / θ * (mainScale n Y Z * log R * n) := by gcongr
    _ = 12 / θ * (mainScale n Y Z * n * log R) := by ring
    _ ≤ 12 / θ * ((intervalPrimes Y Z).card * log n) := by gcongr
    _ = (intervalPrimes Y Z).card * (12 / θ * log n) := by ring
    _ ≤ _ := by gcongr

private theorem large_period {P H N n E V : ℝ} (hp : 0 ≤ P) (hv : 0 ≤ V)
    (hn : 0 < n) (he : 1 ≤ E) (hh : E^4 ≤ H) (hhn : H ≤ n) (hV : H * V ≤ n)
    (hN : 6 * n ≤ N * E) (hc : N ≤ P * (1 + 2 * P + 2 * V)) : E ≤ P := by
  by_contra! h
  have he' : 0 < E := by linarith
  have h₂ : E^2 ≤ H := (pow_le_pow_right₀ he (by decide : 2 ≤ 4)).trans hh
  have h₃ : E^3 ≤ H := (pow_le_pow_right₀ he (by decide : 3 ≤ 4)).trans hh
  have h₄ : E^2 * V ≤ n := (mul_le_mul_of_nonneg_right h₂ hv).trans hV
  have h₅ : 6 * n ≤ E * (1 + 2 * E + 2 * V) * E := by
    refine hN.trans (mul_le_mul_of_nonneg_right (hc.trans ?_) he'.le)
    gcongr
  linarith

theorem eventually_local_period {H R B Y Z : ℕ → ℕ} {V : ℕ → ℝ} {θ η : ℝ}
    (h : raceLogInput H R B Y Z V θ) (hθ : 0 < θ) (hη : 0 < η)
    (hw : ∀ᶠ n : ℕ in atTop, exp (η * sqrt (log n)) ≤ H n) :
    ∀ᶠ n in atTop, oddPrime n ≤ Y n ∧ Y n ≤ Z n ∧ Z n ≤ oddPrime (2*n) ∧
      primeDiscrepancy (Y n) (Z n) 4 (V n) ∧
      ∀ P : ℕ, ((intervalPrimes (Y n) (Z n)).card : ℝ) ≤
        P * (1 + 2 * (P : ℝ) + 2 * V n) → exp (η / 4 * sqrt (log n)) ≤ P := by
  have h₄ := eventually_four h hθ
  obtain ⟨hp,_,hd,_,ht⟩ := h
  filter_upwards [hp, h₄, hw, eventually_ge_atTop 1,
    GapWords.eventually_log_le_exp_sqrt (12/θ) (η/4) (by positivity),
    hd.eventually (lt_mem_nhds (half_lt_self hθ)), ht.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hmem hh hn' hl hd' ht'
  obtain ⟨_,_,hy,hyz,hz,⟨F,hF,ha,hs⟩,hr,_⟩ := hn
  have hf := (single_le_sum (f := F) (fun d _ ↦ hF d) hmem).trans hs
  have hv := (hF 4).trans hf
  obtain ⟨hV,hH,hR⟩ := logCost_controls hn' hr hv ht'.le
  refine ⟨hy,by omega,hz,fun a hcop ↦ (ha 4 hmem a hcop).trans hf,?_⟩
  intro P hc
  refine large_period (Nat.cast_nonneg P) hv (by exact_mod_cast (show 0 < n from hn'))
    (one_le_exp (by positivity)) ?_ (Nat.cast_le.mpr hH) hV
    (primeCount_lower hn' hr hR hθ hl hd') hc
  rw [← exp_nat_mul, show ((4 : ℕ) : ℝ) * (η / 4 * sqrt (log n)) = η * sqrt (log n)
    by push_cast; ring]
  exact hh

end RokickiConstant.MarkedMoments
