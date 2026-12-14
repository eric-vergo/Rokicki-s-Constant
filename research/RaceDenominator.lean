/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceDenominatorTargets
import research.RaceLog
import research.RaceGuard
import research.RaceShellTransfer

/-! # From ordinary residue class discrepancies to odd denominator growth -/

open Filter Real
namespace RokickiConstant.Stammer

open MarkedMoments GapWords

theorem shellMeanSquare_of_exponentialRace (h : exponentialRace) : shellMeanSquare := by
  obtain ⟨H,θ,η,hθ,hη,he⟩ := h
  let C := 192 / log 2
  refine ⟨η/4, by positivity, ?_⟩
  filter_upwards [he, shellPrime_le, eventually_ge_atTop 1,
    eventually_log_le_exp_sqrt (8*C/θ) (η/2) (by positivity)] with n hn hp hn' ht
  obtain ⟨hl,hu,he'⟩ := hn
  have hh : 0 < (H n : ℝ) := (exp_pos _).trans_le hl
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn'
  have haux : 8 * C * log n ≤ θ * exp (η / 2 * sqrt (log n)) := by
    rw [div_mul_eq_mul_div] at ht
    rw [mul_comm θ]
    exact (div_le_iff₀ hθ).mp ht
  have hw : (oddPrime (2*n) : ℝ) + H n ≤ 2 * (C * n * log n) := by
    have : (H n : ℝ) ≤ oddPrime (2*n) := by exact_mod_cast hu
    change _ ≤ C * n * log n at hp
    linarith
  refine ⟨H n, by exact_mod_cast hh, ?_⟩
  let s := sqrt (log n)
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (mul_pos hh hn₀)).mp he')
  calc
    _ ≤ 2 * (C * n * log n) * (2 * exp (η/4*s))^2 :=
      mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = 8 * C * log n * (n * exp (η/2*s)) := by
      rw [show η/2*s = η/4*s + η/4*s by ring, exp_add]
      ring
    _ ≤ θ * exp (η/2*s) * (n * exp (η/2*s)) := mul_le_mul_of_nonneg_right haux (by positivity)
    _ = θ * (exp (η*s) * n) := by
      rw [show η*s = η/2*s + η/2*s by ring, exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hn₀.le) hθ.le

theorem raceDenominatorLaw_proof : raceDenominatorLaw := by
  refine ⟨shellMeanSquare_of_exponentialRace, ?_⟩
  rintro H R B Y Z V θ h hθ ⟨η,hη,hh⟩
  have he := (raceLogLaw_proof _ _ _ _ _ _ _ h).2 (θ/2) (by linarith)
  have hs : shellMeanSquare := by
    apply shellMeanSquare_of_exponentialRace
    refine ⟨H,θ/2,η,by positivity,hη,?_⟩
    filter_upwards [hh,he,h.1] with n hn hE hm
    obtain ⟨_,_,_,hy,hz,_⟩ := hm
    exact ⟨hn, by omega, hE⟩
  exact ⟨hs, shellExcursion_of_meanSquare hs,
    fun hu ↦ (shellDenominatorTransfer_proof hs hu).2⟩

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.raceDenominatorLaw_proof
