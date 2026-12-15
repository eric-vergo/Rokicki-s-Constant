/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformBudget
import research.PrimeTemplateBudget

/-! # Order of the uniform lower bound from a bounded common mean -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

theorem period_error (A δ c : ℝ) (hδ : 0 ≤ δ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, (P:ℝ) ≤ (log n)^A → (P:ℝ)^δ ≤ c*n := by
  have ht := log_power_small ⌈A*δ⌉₊
  filter_upwards [ht.eventually_le_const hc,log_top.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn hl hn₀ P hP
  refine le_trans ?_ ((div_le_iff₀ (by positivity : (0:ℝ)<n)).mp hn)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hP hδ).trans ?_
  rw [← Real.rpow_mul (by linarith : 0 ≤ log n),← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil _)

theorem uniformLaw_of_budget (hs : budgetLaw) : uniformLaw := by
  intro ε hε
  obtain ⟨b,hb,ht⟩ := hs ε hε
  refine ⟨b/24,by positivity,fun A hA ↦ ?_⟩
  filter_upwards [ht A hA,period_error A (3+ε) (b/48) (by positivity) (by positivity)]
    with n hn he P hp hP M D h B hM hD hh hh' hB hB' hd u hu hw y hy a ha
  obtain ⟨μ,f,hf,_,hf'⟩ :=
    uniformBudgetLaw_proof n P M D h B hp hM hD hh hh' hB hB' hd u hu hw y hy a ha
  have hx := (hn P hp hP μ f hf).trans
    (mul_le_mul_of_nonneg_left hf' (by positivity : 0 ≤ (P:ℝ)^(1+ε)))
  have he' := he P hP
  rw [show (3:ℝ)+ε = 1+ε+1+1 by ring,Real.rpow_add_one (by positivity : (P:ℝ) ≠ 0),
    Real.rpow_add_one (by positivity : (P:ℝ) ≠ 0)] at he'
  rw [show (2:ℝ)+ε = 1+ε+1 by ring,Real.rpow_add_one (by positivity : (P:ℝ) ≠ 0)]
  have h₀ : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  linarith only [hx,he',mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (P:ℝ)^(1+ε)*P)]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.uniformLaw_of_budget
