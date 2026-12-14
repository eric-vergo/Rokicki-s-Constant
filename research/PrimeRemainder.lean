/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeRemainderTargets
import research.PrimeCompletion
import research.QuarterFamily

/-! # Uniform control of the nonprincipal term in the centered mixed product -/

open Finset Real
open scoped ComplexConjugate
namespace RokickiConstant.MarkedMoments

theorem centeredTwist_le {m : ℝ} (hm : |m| ≤ 1) (X Z : ℕ) {ℓ : ℕ}
    (χ : DirichletCharacter ℂ ℓ) :
    ‖centeredTwist X Z m χ‖ ≤ ‖primeTwist X Z χ‖ + ‖primeTwist X Z (quarterTwist χ)‖ := by
  have he : centeredTwist X Z m χ =
      primeTwist X Z χ - m * primeTwist X Z (quarterTwist χ) := by
    unfold centeredTwist primeTwist
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rw [quarterEvaluation_proof]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hm

private theorem coefficient_le {H ℓ : ℕ} (hh : 2 ≤ H) (h₁ : H < ℓ) (h₂ : ℓ ≤ 2 * H) :
    ‖(ℓ : ℂ) / (ℓ - 1 : ℂ)^2‖ * (H * sqrt ℓ) ≤ 2 * sqrt (2 * H) := by
  have hl : (2 : ℝ) ≤ ℓ := by exact_mod_cast hh.trans h₁.le
  have hle : (H : ℝ) + 1 ≤ ℓ := by exact_mod_cast h₁
  have he : ‖(ℓ : ℂ) - 1‖ = ℓ - (1 : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [norm_div, norm_pow, Complex.norm_natCast, he, ← mul_assoc]
  refine mul_le_mul ?_ (sqrt_le_sqrt (by exact_mod_cast h₂)) (sqrt_nonneg _) (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (show (0 : ℝ) < ℓ - 1 by linarith))]
  nlinarith [mul_le_mul_of_nonneg_left (show (H : ℝ) ≤ ℓ - 1 by linarith)
      (Nat.cast_nonneg (α := ℝ) ℓ)]

theorem modulusRemainder_le (X Z : ℕ) {H ℓ : ℕ} {m : ℝ} (hh : 2 ≤ H)
    (hm : |m| ≤ 1) (hl : ℓ ∈ testPrimes H) :
    ‖modulusRemainder X Z H ℓ m‖ ≤ 2 * sqrt (2 * H) * quarterMass X Z ℓ := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hl
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
  let : Fact ℓ.Prime := ⟨hp⟩
  unfold modulusRemainder quarterMass
  rw [mul_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro χ _
  rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm ‖centeredTwist _ _ _ _‖, ← mul_assoc]
  refine mul_le_mul ?_ (centeredTwist_le hm X Z χ.val) (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left ((primeCompletionLaw_proof ℓ χ.val χ.property).2 H h₁.le).2
    (norm_nonneg _)).trans (coefficient_le hh h₁ h₂)

theorem primeRemainder_of_quarterFamily (h : quarterFamilyLaw) : primeRemainderLaw := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro X Z H m hx hz hz' hh hs hm
  refine (norm_sum_le _ _).trans ((sum_le_sum fun _ hl ↦
    modulusRemainder_le X Z hh hm hl).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h X Z H hx hz hz' hh hs) (by positivity)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeRemainder_of_quarterFamily
