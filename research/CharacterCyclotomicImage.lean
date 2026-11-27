/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.IntegralDomain

/-! # The image and span of a Dirichlet character of exact order -/

namespace RokickiConstant

variable {K : Type*} [Field K] {q h : ℕ}

private theorem exists_primitive_unit_value (χ : DirichletCharacter K q)
    (hχ : orderOf χ = h) : ∃ u : (ZMod q)ˣ, IsPrimitiveRoot (χ u) h := by
  let f := χ.toUnitHom
  let g : f.range →* K := (Units.coeHom K).comp f.range.subtype
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : IsCyclic f.range := isCyclic_of_injective_ringHom g
    (Units.val_injective.comp Subtype.val_injective)
  obtain ⟨z, hz⟩ := IsCyclic.exists_monoid_generator (α := f.range)
  obtain ⟨u, hu⟩ := z.property
  have hu' : g z = χ u := by rw [← MulChar.coe_toUnitHom χ u, hu]; rfl
  have he (v : (ZMod q)ˣ) : ∃ n : ℕ, χ v = χ u ^ n := by
    let z' : f.range := ⟨f v, ⟨v, rfl⟩⟩
    obtain ⟨n, hn⟩ := hz z'
    refine ⟨n, ?_⟩
    have hp := congrArg g hn
    rw [map_pow, hu'] at hp
    exact hp.symm
  refine ⟨u, IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  rw [← hχ]
  have hpow (n : ℕ) (hn : χ ^ n = 1) (v : (ZMod q)ˣ) : χ v ^ n = 1 := by
    rw [← MulChar.pow_apply_coe, hn, MulChar.one_apply_coe]
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one (hpow _ (pow_orderOf_eq_one χ) u)
  · apply orderOf_dvd_of_pow_eq_one
    apply MulChar.ext
    intro v
    obtain ⟨n, hn⟩ := he v
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hn, ← pow_mul, Nat.mul_comm, pow_mul,
      pow_orderOf_eq_one, one_pow]

/-- The unit values of a character of order `h` are exactly the `h`-th roots of unity. -/
theorem character_range_units_eq_roots (χ : DirichletCharacter K q) (hh : 0 < h)
    (hχ : orderOf χ = h) :
    Set.range (fun u : (ZMod q)ˣ ↦ χ u) = {x : K | x ^ h = 1} := by
  have : NeZero h := ⟨hh.ne'⟩
  obtain ⟨u, hu⟩ := exists_primitive_unit_value χ hχ
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    change χ v ^ h = 1
    rw [← MulChar.pow_apply_coe, ← hχ, pow_orderOf_eq_one, MulChar.one_apply_coe]
  · intro hx
    obtain ⟨n, -, hn⟩ := hu.eq_pow_of_pow_eq_one hx
    refine ⟨u ^ n, ?_⟩
    change χ (↑(u ^ n)) = x
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact hn

/-- In the cyclotomic coefficient field, the character's unit values span the whole field. -/
theorem character_span_units_eq_top [CharZero K] [IsCyclotomicExtension {h} ℚ K]
    (χ : DirichletCharacter K q) (hh : 0 < h) (hχ : orderOf χ = h) :
    Submodule.span ℚ (Set.range (fun u : (ZMod q)ˣ ↦ χ u)) = ⊤ := by
  have : NeZero h := ⟨hh.ne'⟩
  obtain ⟨u, hu⟩ := exists_primitive_unit_value χ hχ
  rw [eq_top_iff, ← (hu.powerBasis ℚ).basis.span_eq]
  apply Submodule.span_mono
  rintro x ⟨n, rfl⟩
  refine ⟨u ^ (n : ℕ), ?_⟩
  change χ (↑(u ^ (n : ℕ))) = _
  rw [Units.val_pow_eq_pow_val, map_pow, PowerBasis.basis_eq_pow, IsPrimitiveRoot.powerBasis_gen]

/-- A character of order greater than one has zero sum over the units. -/
theorem character_sum_units_eq_zero [NeZero q] (χ : DirichletCharacter K q) (hh : 1 < h)
    (hχ : orderOf χ = h) : ∑ u : (ZMod q)ˣ, χ u = 0 := by
  obtain ⟨u, hu⟩ := exists_primitive_unit_value χ hχ
  have hu' : χ u ≠ 1 := by
    intro he
    have he' := hu.eq_orderOf
    rw [he, orderOf_one] at he'
    omega
  have hp := Equiv.sum_comp (Equiv.mulLeft u) (fun v : (ZMod q)ˣ ↦ χ v)
  change (∑ v : (ZMod q)ˣ, χ (↑(u * v))) = _ at hp
  simp only [Units.val_mul, map_mul, ← Finset.mul_sum] at hp
  have hzero : (χ u - 1) * (∑ v : (ZMod q)ˣ, χ v) = 0 := by
    rw [sub_mul, one_mul, hp, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hu')

/-- Any field with a primitive fifth root admits an order-five character modulo eleven. -/
theorem exists_character_order_five_mod_eleven {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    ∃ χ : DirichletCharacter K 11, orderOf χ = 5 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let E : (ZMod 11)ˣ ≃* Multiplicative (ZMod 10) :=
    mulEquivOfCyclicCardEq (by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]
      change 10 = Nat.card (ZMod 10)
      rw [Nat.card_eq_fintype_card, ZMod.card])
  let F : Multiplicative (ZMod 5) ≃* rootsOfUnity 5 K :=
    mulEquivOfCyclicCardEq (by
      rw [Nat.card_eq_fintype_card, hζ.card_rootsOfUnity]
      exact ZMod.card 5)
  let R := ZMod.castHom (by decide : 5 ∣ 10) (ZMod 5)
  let f : (ZMod 11)ˣ →* rootsOfUnity 5 K :=
    F.toMonoidHom.comp (R.toAddMonoidHom.toMultiplicative.comp E.toMonoidHom)
  have hf : Function.Surjective f :=
    F.surjective.comp ((ZMod.castHom_surjective (by decide : 5 ∣ 10)).comp E.surjective)
  let χ : DirichletCharacter K 11 := MulChar.ofUnitHom ((rootsOfUnity 5 K).subtype.comp f)
  have hvalue (u : (ZMod 11)ˣ) : χ u = (((f u : rootsOfUnity 5 K) : Kˣ) : K) :=
    MulChar.ofUnitHom_coe _ _
  refine ⟨χ, Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    apply MulChar.ext
    intro u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hvalue]
    exact (mem_rootsOfUnity' 5 (f u : Kˣ)).mp (f u).property
  · obtain ⟨u, hu⟩ := hf (rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one)
    have hpow := pow_orderOf_eq_one χ
    have hval : χ u = ζ := by rw [hvalue, hu]; rfl
    have hh := congrArg (fun ψ : DirichletCharacter K 11 ↦ ψ u) hpow
    change (χ ^ orderOf χ) u = (1 : DirichletCharacter K 11) u at hh
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hval] at hh
    exact (hζ.pow_eq_one_iff_dvd _).mp hh

end RokickiConstant

#print axioms RokickiConstant.character_range_units_eq_roots
#print axioms RokickiConstant.character_span_units_eq_top
#print axioms RokickiConstant.character_sum_units_eq_zero
#print axioms RokickiConstant.exists_character_order_five_mod_eleven
