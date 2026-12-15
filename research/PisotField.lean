/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotFieldTargets
import Mathlib.FieldTheory.PrimitiveElement

/-! # The real embedding determines the field -/

open Real IntermediateField
namespace RokickiConstant.Pisot

theorem primitiveLaw_proof (K : Type*) [Field K] [NumberField K] : primitiveLaw K := by
  intro ι β hb
  let σ := Complex.ofRealHom.comp ι
  rw [Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ ↦ IsAlgClosed.splits _)
    β σ.toRatAlgHom]
  intro ψ he
  by_contra hn
  have hne : ψ.toRingHom ≠ σ := fun h ↦ hn (congrArg RingHom.toRatAlgHom h.symm)
  have hc := hb.2.2 ψ.toRingHom hne
  change ‖ψ β‖ < 1 at hc
  rw [← he] at hc
  change ‖((ι β : ℝ) : ℂ)‖ < 1 at hc
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hb.2.1)] at hc
  exact hb.2.1.not_ge hc.le

theorem golden_field :
    IntermediateField.adjoin ℚ ({goldenRatio} : Set ℝ) =
      IntermediateField.adjoin ℚ ({√5} : Set ℝ) := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff] <;> apply Set.singleton_subset_iff.mpr
  · exact div_mem (add_mem (one_mem _) (mem_adjoin_simple_self ℚ _)) (by norm_num)
  · rw [show √5 = 2 * goldenRatio - 1 by unfold goldenRatio; ring]
    exact sub_mem (mul_mem (by norm_num) (mem_adjoin_simple_self ℚ _)) (one_mem _)

theorem quadraticLaw_of_golden (h : goldenLaw) : quadraticLaw := by
  unfold quadraticLaw
  rw [← golden_field]
  exact h

end RokickiConstant.Pisot

#print axioms RokickiConstant.Pisot.primitiveLaw_proof
#print axioms RokickiConstant.Pisot.quadraticLaw_of_golden
