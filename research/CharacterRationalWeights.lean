/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterRationalWeightTargets
import research.CharacterSubgroupRank
import research.CharacterCyclotomicRestriction
import Mathlib.NumberTheory.Cyclotomic.Gal

/-! # Rational-valued rational combinations of complex characters -/

namespace RokickiConstant

open Finset

variable {q : ℕ} [NeZero q]

/-- Fourier inversion for a rational combination, using the original characters on all
residues. Every nonunit contributes zero. -/
private theorem sum_weight_mul_inv_character (c : DirichletCharacter ℂ q → ℚ)
    (χ : DirichletCharacter ℂ q) :
    (∑ x : ZMod q, (∑ ψ : DirichletCharacter ℂ q, (c ψ : ℂ) * ψ x) * (χ x)⁻¹) =
      (c χ : ℂ) * Fintype.card (ZMod q)ˣ := by
  classical
  have hsum (ψ : DirichletCharacter ℂ q) : (∑ x : ZMod q, ψ x * (χ x)⁻¹) =
      if ψ = χ then (Fintype.card (ZMod q)ˣ : ℂ) else 0 := by
    simp only [← MulChar.inv_apply_eq_inv', ← MulChar.mul_apply]
    split_ifs with h
    · subst ψ
      rw [mul_inv_cancel, MulChar.sum_one_eq_card_units]
    · exact MulChar.sum_eq_zero_of_ne_one (fun he ↦ h (mul_inv_eq_one.mp he))
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, hsum, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- The automorphism sending a primitive root to its coprime power sends every root of unity
of order dividing the same exponent to that power. -/
private theorem exists_aut_pow_roots {K : Type*} [Field K] [CharZero K] {h j : ℕ}
    [NeZero h] [IsCyclotomicExtension {h} ℚ K] (hj : h.Coprime j) :
    ∃ σ : K ≃ₐ[ℚ] K, ∀ x : K, x ^ h = 1 → σ x = x ^ j := by
  let ζ := IsCyclotomicExtension.zeta h ℚ K
  have hζ : IsPrimitiveRoot ζ h := IsCyclotomicExtension.zeta_spec h ℚ K
  have hμ := hζ.pow_of_coprime j hj.symm
  let σ := IsCyclotomicExtension.fromZetaAut hμ
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos h))
  have hσ : σ ζ = ζ ^ j := IsCyclotomicExtension.fromZetaAut_spec hμ _
  refine ⟨σ, fun x hx ↦ ?_⟩
  obtain ⟨a, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [map_pow, hσ, pow_right_comm]

omit [NeZero q] in
private theorem unit_pow_order {F : Type*} [Field F] (χ : DirichletCharacter F q)
    (u : (ZMod q)ˣ) : χ u ^ orderOf χ = 1 := by
  rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]

/-- Rationality of the digit weights implies equality of Fourier coefficients along generators
of the same cyclic subgroup. The field automorphism acts only on finite Fourier inversion. -/
private theorem coeff_eq_of_pointwise_rat (c : DirichletCharacter ℂ q → ℚ)
    (hw : ∀ u : (ZMod q)ˣ, ∃ r : ℚ, (r : ℂ) = ∑ χ : DirichletCharacter ℂ q, (c χ : ℂ) * χ u)
    (χ ψ : DirichletCharacter ℂ q) (heq : Subgroup.zpowers χ = Subgroup.zpowers ψ) :
    c χ = c ψ := by
  classical
  obtain ⟨j, rfl⟩ := (isOfFinOrder_of_finite χ).mem_powers_iff_mem_zpowers.mpr
    (heq.symm ▸ Subgroup.mem_zpowers ψ)
  have hj : j.Coprime (orderOf χ) := mem_zpowers_pow_iff.mp (heq ▸ Subgroup.mem_zpowers χ)
  let h := orderOf χ
  have hh : 0 < h := (isOfFinOrder_of_finite χ).orderOf_pos
  let : NeZero h := ⟨hh.ne'⟩
  let K := complexCharacterField h
  have hζ := Complex.isPrimitiveRoot_exp h hh.ne'
  let : IsCyclotomicExtension {h} ℚ (complexCharacterField h) := by
    change IsCyclotomicExtension {h} ℚ (complexCharacterField h).toSubalgebra
    rw [complexCharacterField, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (hζ.isIntegral hh).tower_top.isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  obtain ⟨ξ, hξ, hcast⟩ := exists_character_adjoin_primitiveRoot χ hh rfl hζ
  obtain ⟨σ, hσ⟩ := exists_aut_pow_roots (K := complexCharacterField h) hj.symm
  have hpow (x : ZMod q) : σ (ξ x) = (ξ ^ j) x := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      rw [MulChar.pow_apply_coe]
      apply hσ
      simpa only [hξ] using unit_pow_order ξ u
    · rw [ξ.map_nonunit hx, map_zero, (ξ ^ j).map_nonunit hx]
  have hweight (x : ZMod q) : ∃ r : ℚ,
      (r : ℂ) = ∑ φ : DirichletCharacter ℂ q, (c φ : ℂ) * φ x := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      exact hw u
    · exact ⟨0, by simp [MulChar.map_nonunit _ hx]⟩
  choose w hw' using hweight
  have fourier (φ : DirichletCharacter K q) (ψ : DirichletCharacter ℂ q)
      (he : ∀ x, (φ x : ℂ) = ψ x) :
      (∑ x : ZMod q, (w x : K) * (φ x)⁻¹) = (c ψ : K) * Fintype.card (ZMod q)ˣ := by
    apply K.val.injective
    simp only [map_sum, map_mul, map_inv₀, map_ratCast, map_natCast]
    change (∑ x : ZMod q, (w x : ℂ) * (φ x : ℂ)⁻¹) = _
    simp_rw [he, hw']
    exact sum_weight_mul_inv_character c ψ
  have h1 := congrArg σ (fourier ξ χ hcast)
  have hc (x : ZMod q) : ((ξ ^ j) x : ℂ) = (χ ^ j) x := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      simp only [MulChar.pow_apply_coe, IntermediateField.coe_pow, hcast]
    · simp [MulChar.map_nonunit _ hx]
  simp only [map_sum, map_mul, map_inv₀, map_ratCast, map_natCast, hpow, fourier _ _ hc] at h1
  exact_mod_cast (mul_right_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := (ZMod q)ˣ)))
    h1).symm

/-- Rational linear combinations of the characters give pointwise rational weights exactly
when their coefficients are constant on generators of each cyclic subgroup. -/
theorem characterRationalWeightClassification : CharacterRationalWeightClassification q := by
  classical
  intro c
  constructor
  · exact coeff_eq_of_pointwise_rat c
  · intro hc u
    let D := DirichletCharacter ℂ q
    let I := CharacterCyclicSubgroup q
    let : Finite I := (Set.finite_range (Subgroup.zpowers (G := D))).to_subtype
    let : Fintype I := Fintype.ofFinite I
    let T (χ : D) : I := ⟨Subgroup.zpowers χ, χ, rfl⟩
    let a (C : I) := c C.property.choose
    have ha (χ : D) : a (T χ) = c χ := hc _ _ (T χ).property.choose_spec
    choose w hw using (fun C : I ↦ exists_int_sum_characterGenerators C u)
    refine ⟨∑ C : I, a C * (w C : ℚ), ?_⟩
    push_cast
    simp_rw [hw, mul_sum]
    have ht (χ : D) (C : I) : Subgroup.zpowers χ = C.val ↔ T χ = C := by
      change (T χ).val = C.val ↔ T χ = C
      exact Subtype.ext_iff.symm
    simp_rw [ht]
    rw [← sum_fiberwise_of_maps_to (g := T) (t := univ) (fun _ _ ↦ mem_univ _)
      (fun χ : D ↦ (c χ : ℂ) * χ u)]
    apply sum_congr rfl
    intro C _
    apply sum_congr rfl
    intro χ hχ
    rw [← (mem_filter.mp hχ).2, ha]

end RokickiConstant
