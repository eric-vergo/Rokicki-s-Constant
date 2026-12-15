/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitWeakDensity
import research.DigitFourier

/-! # Character integrals for the angular energy and the proposed limit -/

open Filter Topology Real
open scoped ComplexConjugate
namespace RokickiConstant.Angular

local instance : Fact (0 < 2*π) := ⟨by positivity⟩

theorem candidate_character (n : ℤ) :
    candidate (fourier (-n)) = if n = 0 then 1 else 1/2 := by
  have h := fourierCoeff_eq_intervalIntegral (fun _ : AddCircle (2*π) ↦ (1:ℂ)) n (-π)
  rw [fourierCoeff_const,show -π + 2*π = π by ring] at h
  simp only [smul_eq_mul,mul_one,Complex.real_smul] at h
  rw [candidate,fourier_eval_zero]
  have he : angleMean (fun _ ↦ 1) (fourier (-n)) = (Pi.single 0 1 : ℤ → ℂ) n := by
    rw [angleMean,intervalIntegral.integral_const,smul_eq_mul,
      show π - -π = 2*π by ring,mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
    simp only [Complex.ofReal_one,mul_one]
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat,one_div,Complex.ofReal_inv,inv_mul_eq_div] using h.symm
  rw [he]
  by_cases hn : n = 0
  · norm_num [hn]
  · simp [hn]

private theorem character_phase (d : ℕ) (θ : ℝ) :
    fourier (-(d:ℤ)) (θ : AddCircle (2*π)) = modePhase d θ := by
  rw [fourier_coe_apply,modePhase]
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp

theorem normalized_character (r : ℝ) (d : ℕ) :
    atRadius r (fourier (-(d:ℤ))) = energyMode r d / energyMode r 0 := by
  have he : energyMode r 0 = ((arcMass r π : ℝ) : ℂ) / (2*π:ℂ) := by
    simp [energyMode,arcMass,← intervalIntegral.integral_ofReal]
  have hp : (2*π:ℂ) ≠ 0 := by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)
  rw [he,energyMode,div_div_div_cancel_right₀ hp,atRadius,angleMean]
  simp_rw [character_phase]
  rfl

theorem negative_character (r : ℝ) (n : ℤ) :
    atRadius r (fourier (-n)) = conj (atRadius r (fourier n)) := by
  simp only [atRadius,angleMean,fourier_neg,map_div₀,Complex.conj_ofReal,
    ← intervalIntegral.intervalIntegral_conj,map_mul]

end RokickiConstant.Angular
