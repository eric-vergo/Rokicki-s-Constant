/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos240.Kummer
import research.SexticRadicals

/-! # Degree of the sextic eligibility field -/

open Towers.CField.KTheory
namespace RokickiConstant.SexticNonresidue

local notation "K₆" => CyclotomicField 6 ℚ
local notation "twoUnit" => Units.mk0 (2 : K₆) (by norm_num)

/-- The sixth-power class of two has full order over the sixth cyclotomic field. -/
theorem orderOf_two_sextic_powerClass : orderOf (powerClass 6 twoUnit) = 6 := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (N := (powMonoidHom 6 : K₆ˣ →* K₆ˣ).range) _).mpr
      ⟨twoUnit,rfl⟩
  · let m := orderOf (powerClass 6 twoUnit)
    have h : (powerClass 6 twoUnit)^m = 1 := pow_orderOf_eq_one _
    rw [← map_pow] at h
    obtain ⟨a,ha⟩ := (QuotientGroup.eq_one_iff
      (N := (powMonoidHom 6 : K₆ˣ →* K₆ˣ).range) _).mp h
    have he : (a : K₆)^6 = 2^m := congrArg Units.val ha
    exact six_dvd_exponent_of_cyclotomic (ι := Unit) (fun _ ↦ 2) (fun _ ↦ Nat.prime_two)
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ m) (by simpa using he) ()

set_option backward.isDefEq.respectTransparency false in
/-- The field formed by adjoining any sixth root of two to the sixth
cyclotomic field has absolute degree twelve, given the order of its power class. -/
theorem sextic_eligible_degree_of_order
    (Ω : Type) [Field Ω] [Algebra K₆ Ω] [IsAlgClosure K₆ Ω]
    [Algebra ℚ Ω] [IsScalarTower ℚ K₆ Ω]
    (horder : orderOf (powerClass 6 twoUnit) = 6)
    (a : Ω) (ha : a ^ 6 = 2) :
    Module.finrank ℚ ↥(IntermediateField.adjoin K₆ {a}) = 12 := by
  let : Algebra ℚ K₆ := CyclotomicField.algebra 6 ℚ
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K₆ Ω).injective
  let L := IntermediateField.adjoin K₆ ({a} : Set Ω)
  let x := powerClass 6 twoUnit
  have hc : Nat.card (Subgroup.zpowers x) = 6 := (Nat.card_zpowers x).trans horder
  have hf : Finite (Subgroup.zpowers x) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let B : PCSubgro K₆ 6 := ⟨Subgroup.zpowers x, Set.toFinite _⟩
  let z := IsCyclotomicExtension.zeta 6 ℚ K₆
  have hz : IsPrimitiveRoot z 6 := IsCyclotomicExtension.zeta_spec 6 ℚ K₆
  have hroots : (primitiveRoots 6 K₆).Nonempty := ⟨z, (mem_primitiveRoots (by decide)).mpr hz⟩
  have hd : Module.finrank K₆ (kummerField K₆ Ω 6 (by decide) B) = 6 := by
    rw [finrank_kummer_field (K := K₆) (Omega := Ω) 6 (by decide) hroots, PCSubgro.card_eq_card]
    exact hc
  have hle : kummerField K₆ Ω 6 (by decide) B ≤ L := by
    apply field_radical_classes K₆ Ω 6 (by decide) hz
    apply Subgroup.zpowers_le.mpr
    let y : L := ⟨a, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
    have ha₀ : a ≠ 0 := by intro h; norm_num [h] at ha
    have hy₀ : y ≠ 0 := fun e ↦ ha₀ (congrArg Subtype.val e)
    refine ⟨twoUnit, ⟨Units.mk0 y hy₀, ?_⟩, rfl⟩
    apply Units.ext
    apply Subtype.ext
    change a^6 = algebraMap K₆ Ω 2
    rw [ha, map_ofNat]
  have ha6 : a^6 ∈ (⊥ : IntermediateField K₆ Ω) :=
    IntermediateField.mem_bot.mpr ⟨2, by rw [ha,map_ofNat]⟩
  have hu := finrank_adjoin_pow 6 (by decide) a ha6
  have hdim : FiniteDimensional K₆ L := dimensional_adjoin_pow 6 (by decide)
    _ (Set.finite_singleton a) (fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ ha6)
  have heq : kummerField K₆ Ω 6 (by decide) B = L :=
    IntermediateField.eq_of_le_of_finrank_le hle (hu.trans hd.ge)
  have hL : Module.finrank K₆ L = 6 := heq ▸ hd
  have hK : Module.finrank ℚ K₆ = 2 := by
    rw [IsCyclotomicExtension.finrank K₆ (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 6))]
    decide
  change Module.finrank ℚ L = _
  rw [← Module.finrank_mul_finrank ℚ K₆ L, hK,hL]

/-- The sextic eligibility field has absolute degree twelve. -/
theorem sextic_eligible_degree
    (Ω : Type) [Field Ω] [Algebra K₆ Ω] [IsAlgClosure K₆ Ω]
    [Algebra ℚ Ω] [IsScalarTower ℚ K₆ Ω] (a : Ω) (ha : a^6 = 2) :
    Module.finrank ℚ ↥(IntermediateField.adjoin K₆ {a}) = 12 :=
  sextic_eligible_degree_of_order Ω orderOf_two_sextic_powerClass a ha

end RokickiConstant.SexticNonresidue

#print axioms RokickiConstant.SexticNonresidue.sextic_eligible_degree
