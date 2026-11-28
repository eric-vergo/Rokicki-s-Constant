/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos240.Kummer
import research.DyadicTwoKernel

/-! # Degree of the octic eligibility field -/

open Towers.CField.KTheory
namespace RokickiConstant.DyadicNonresidue

local notation "K₈" => CyclotomicField 8 ℚ
local notation "twoUnit" => Units.mk0 (2 : K₈) (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- The field formed by adjoining any eighth root of two to the eighth
cyclotomic field has absolute degree sixteen, given the order of its power class. -/
theorem octic_eligible_degree_of_order
    (Ω : Type) [Field Ω] [Algebra K₈ Ω] [IsAlgClosure K₈ Ω]
    [Algebra ℚ Ω] [IsScalarTower ℚ K₈ Ω]
    (horder : orderOf (powerClass 8 twoUnit) = 4)
    (a : Ω) (ha : a ^ 8 = 2) :
    Module.finrank ℚ ↥(IntermediateField.adjoin K₈ {a}) = 16 := by
  let : Algebra ℚ K₈ := CyclotomicField.algebra 8 ℚ
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K₈ Ω).injective
  let L := IntermediateField.adjoin K₈ ({a} : Set Ω)
  let x := powerClass 8 twoUnit
  have hc : Nat.card (Subgroup.zpowers x) = 4 := (Nat.card_zpowers x).trans horder
  have hf : Finite (Subgroup.zpowers x) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let B : PCSubgro K₈ 8 := ⟨Subgroup.zpowers x, Set.toFinite _⟩
  let z := IsCyclotomicExtension.zeta 8 ℚ K₈
  have hz : IsPrimitiveRoot z 8 := IsCyclotomicExtension.zeta_spec 8 ℚ K₈
  have hroots : (primitiveRoots 8 K₈).Nonempty := ⟨z, (mem_primitiveRoots (by decide)).mpr hz⟩
  have hd : Module.finrank K₈ (kummerField K₈ Ω 8 (by decide) B) = 4 := by
    rw [finrank_kummer_field (K := K₈) (Omega := Ω) 8 (by decide) hroots, PCSubgro.card_eq_card]
    exact hc
  have hle : kummerField K₈ Ω 8 (by decide) B ≤ L := by
    apply field_radical_classes K₈ Ω 8 (by decide) hz
    apply Subgroup.zpowers_le.mpr
    let y : L := ⟨a, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
    have ha₀ : a ≠ 0 := by intro h; norm_num [h] at ha
    have hy₀ : y ≠ 0 := fun e ↦ ha₀ (congrArg Subtype.val e)
    refine ⟨twoUnit, ⟨Units.mk0 y hy₀, ?_⟩, rfl⟩
    apply Units.ext
    apply Subtype.ext
    change a^8 = algebraMap K₈ Ω 2
    rw [ha, map_ofNat]
  let b := z + z⁻¹
  have hb : b^2 = 2 := square_add_inv_of_primitive_eighth_root hz
  have hs : (a^4)^2 = (algebraMap K₈ Ω b)^2 := by
    rw [← map_pow, hb, ← pow_mul, ha, map_ofNat]
  have ha4 : a^4 ∈ (⊥ : IntermediateField K₈ Ω) := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with h | h
    · exact IntermediateField.mem_bot.mpr ⟨b,h.symm⟩
    · exact IntermediateField.mem_bot.mpr ⟨-b,by rw [map_neg,h]⟩
  have hu := finrank_adjoin_pow 4 (by decide) a ha4
  have hdim : FiniteDimensional K₈ L := dimensional_adjoin_pow 4 (by decide)
    _ (Set.finite_singleton a) (fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ ha4)
  have heq : kummerField K₈ Ω 8 (by decide) B = L :=
    IntermediateField.eq_of_le_of_finrank_le hle (hd ▸ hu)
  have hL : Module.finrank K₈ L = 4 := heq ▸ hd
  have hK : Module.finrank ℚ K₈ = 4 := by
    rw [IsCyclotomicExtension.finrank K₈ (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))]
    decide
  change Module.finrank ℚ L = _
  rw [← Module.finrank_mul_finrank ℚ K₈ L, hK,hL]

/-- The octic eligibility field has absolute degree sixteen. -/
theorem octic_eligible_degree
    (Ω : Type) [Field Ω] [Algebra K₈ Ω] [IsAlgClosure K₈ Ω]
    [Algebra ℚ Ω] [IsScalarTower ℚ K₈ Ω] (a : Ω) (ha : a^8 = 2) :
    Module.finrank ℚ ↥(IntermediateField.adjoin K₈ {a}) = 16 :=
  octic_eligible_degree_of_order Ω orderOf_two_octic_powerClass a ha

end RokickiConstant.DyadicNonresidue

#print axioms RokickiConstant.DyadicNonresidue.octic_eligible_degree
