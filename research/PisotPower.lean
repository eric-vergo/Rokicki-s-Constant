/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotPowerTargets
import research.PisotGolden
import research.PisotField

/-! # The base field remains excluded at every positive reciprocal power -/

open Real
namespace RokickiConstant.Pisot

theorem contracts.pow {K : Type*} [Field K] {ι : K →+* ℝ} {β : K}
    (hb : contracts ι β) {m : ℕ} (hm : 0 < m) : contracts ι (β^m) := by
  refine ⟨hb.1.pow _,?_,fun σ hσ ↦ ?_⟩
  · rw [map_pow]
    exact one_lt_pow₀ hb.2.1 hm.ne'
  · rw [map_pow,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hb.2.2 σ hσ) hm.ne'

theorem powerLaw_of_digits {K : Type*} [Field K] {ι : K →+* ℝ} {β : K}
    (hb : contracts ι β) (h : ∀ γ, contracts ι γ → digitLaw ι γ) :
    powerLaw ι β := by
  intro m hm x he
  apply h _ (hb.pow hm) x
  apply Complex.ofReal_injective
  rw [← he,digitSeries,Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [map_pow]
  push_cast
  simp [div_eq_mul_inv]

theorem goldenPowerLaw_of_power
    (h : ∀ {K : Type} [Field K] [NumberField K] {ι : K →+* ℝ} {β : K},
      contracts ι β → powerLaw ι β) : goldenPowerLaw := by
  let : FiniteDimensional ℚ goldenField := golden_finite
  let : NumberField goldenField := NumberField.mk
  intro m hm x hx
  rw [← golden_field] at hx
  exact h golden_contracts m hm ⟨x,hx⟩

end RokickiConstant.Pisot

#print axioms RokickiConstant.Pisot.powerLaw_of_digits
#print axioms RokickiConstant.Pisot.goldenPowerLaw_of_power
