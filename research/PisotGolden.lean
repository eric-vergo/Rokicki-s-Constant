/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotDigitTargets

/-! # A real quadratic Pisot specialization -/

open Real Polynomial IntermediateField
namespace RokickiConstant.Pisot

private theorem integral_of_square {K : Type*} [Field K] {x : K}
    (hx : x^2 = x + 1) : IsIntegral ℤ x := by
  refine ⟨X^2 - (X + 1), monic_X_pow_sub ?_, ?_⟩
  · exact lt_of_le_of_lt (degree_add_le _ _) (by simp)
  · simp [hx]

theorem goldenLaw_of_digits
    (h : ∀ {K : Type} [Field K] [NumberField K] {ι : K →+* ℝ} {β : K},
      contracts ι β → digitLaw ι β) : goldenLaw := by
  let K := IntermediateField.adjoin ℚ ({goldenRatio} : Set ℝ)
  let β : K := ⟨goldenRatio, mem_adjoin_simple_self ℚ _⟩
  let ι := K.val.toRingHom
  have hβ : β^2 = β + 1 := ι.injective (by
    rw [map_pow,map_add,map_one]
    exact goldenRatio_sq)
  have hi : IsIntegral ℚ goldenRatio := (integral_of_square goldenRatio_sq).tower_top
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  let : NumberField K := NumberField.mk
  have hc : contracts ι β := by
    refine ⟨integral_of_square hβ,one_lt_goldenRatio,?_⟩
    intro σ hne
    have hh := congrArg σ hβ
    rw [map_pow,map_add,map_one] at hh
    have hr : (goldenRatio : ℂ)^2 = goldenRatio + 1 := by exact_mod_cast goldenRatio_sq
    have hz : (σ β - goldenRatio) * (σ β - (1 - goldenRatio)) = 0 := by
      linear_combination hh - hr
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · exfalso
      apply hne
      have he : σ.toRatAlgHom = (Complex.ofRealHom.comp ι).toRatAlgHom := by
        apply adjoin_algHom_ext ℚ
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst x
        exact sub_eq_zero.mp h₁
      exact congrArg AlgHom.toRingHom he
    · rw [sub_eq_zero.mp h₂, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, one_sub_goldenConj, abs_lt]
      exact ⟨neg_one_lt_goldenConj,goldenConj_neg.trans zero_lt_one⟩
  intro hx
  exact h hc ⟨_,hx⟩ rfl

end RokickiConstant.Pisot

#print axioms RokickiConstant.Pisot.goldenLaw_of_digits
