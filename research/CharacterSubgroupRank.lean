/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterSubgroupTargets
import research.CharacterOrbitWeights

/-! # Independence of all generator sums for a fixed modulus -/

open Finset
namespace RokickiConstant

variable {q b : ℕ} [NeZero q]

omit [NeZero q] in
open Classical in
/-- Every generator sum assigns an integer weight to each reduced residue class. -/
theorem exists_int_sum_characterGenerators (C : CharacterCyclicSubgroup q) (u : (ZMod q)ˣ) :
    ∃ z : ℤ, (z : ℂ) = ∑ χ : DirichletCharacter ℂ q with Subgroup.zpowers χ = C.val, χ u := by
  classical
  let S := C.val
  let f : S →* ℂ :=
    { toFun := fun g ↦ g.val u
      map_one' := MulChar.one_apply_coe _
      map_mul' := fun _ _ ↦ rfl }
  have h (χ : DirichletCharacter ℂ q) : Subgroup.zpowers χ = S ↔
      χ ∈ S ∧ orderOf χ = Nat.card S := by
    constructor
    · intro he
      rw [← he]
      exact ⟨Subgroup.mem_zpowers _, (Nat.card_zpowers χ).symm⟩
    · rintro ⟨hmem, hord⟩
      exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
        (by rw [Nat.card_zpowers, hord])
  obtain ⟨z, hz⟩ := exists_int_sum_exactOrder f (Nat.card_pos (α := S))
  refine ⟨z, hz.trans ?_⟩
  have ho (χ : S) : orderOf χ = orderOf χ.val :=
    (orderOf_injective S.subtype Subtype.val_injective χ).symm
  simp only [sum_filter, ho]
  change (∑ a : S, if orderOf a.val = Nat.card S then a.val u else 0) = _
  rw [← Finset.sum_subtype (univ.filter (fun χ ↦ χ ∈ S)) (fun χ ↦ by simp)
    (fun χ : DirichletCharacter ℂ q ↦ if orderOf χ = Nat.card S then χ u else 0)]
  simp only [sum_filter]
  apply sum_congr rfl
  intro χ _
  by_cases hc : χ ∈ S <;> simp [h, hc, S]

/-- The trivial subgroup gives the principal geometric series. -/
theorem characterGeneratorReading_trivial (hb : 2 ≤ b) :
    characterGeneratorReading (q := q) b ⟨⊥, 1, Subgroup.zpowers_eq_bot.mpr rfl⟩ =
      1 / ((b : ℂ) - 1) := by
  classical
  simp only [characterGeneratorReading, Subgroup.zpowers_eq_bot, sum_filter, sum_ite_eq',
    mem_univ, ite_true, MulChar.one_apply_coe]
  have hs := tsum_comp_coprimePrimeUnit_div_pow (q := q) hb (fun _ ↦ (1 : ℂ))
  simp only [one_mul, ← Complex.ofReal_sum, Real.sum_unitClassConstant hb] at hs
  push_cast at hs
  exact hs

/-- The actual complex generator reading equals a real series whose weights are integers. -/
theorem characterGeneratorReading_eq_integerWeightedSum (hb : 2 ≤ b)
    (C : CharacterCyclicSubgroup q) :
    ∃ w : (ZMod q)ˣ → ℤ, characterGeneratorReading b C =
      ((Real.weightedResidueConstant q b (fun u ↦ (w u : ℚ)) : ℝ) : ℂ) := by
  classical
  choose w hw using exists_int_sum_characterGenerators C
  refine ⟨w, ?_⟩
  rw [Real.weightedResidueConstant_eq_sum hb, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, Rat.cast_intCast, Complex.ofReal_intCast, hw, sum_mul]
  conv_rhs => rw [sum_comm]
  unfold characterGeneratorReading
  apply sum_congr rfl
  intro χ _
  exact tsum_comp_coprimePrimeUnit_div_pow (q := q) hb (fun u ↦ χ u)

/-- The generator readings of all distinct cyclic subgroups of the full complex character
group are rationally independent, including subgroups of equal order. -/
theorem ShiuHypothesis.characterGeneratorRank (H : ShiuHypothesis q) (hb : 2 ≤ b) :
    CharacterGeneratorRank q b := by
  classical
  let D := DirichletCharacter ℂ q
  let I := CharacterCyclicSubgroup q
  let : Finite I := Set.finite_range (Subgroup.zpowers (G := D)) |>.to_subtype
  let : Fintype I := Fintype.ofFinite I
  let T (χ : D) : I := ⟨Subgroup.zpowers χ, χ, rfl⟩
  have hT (χ : D) (C : I) : T χ = C ↔ Subgroup.zpowers χ = C.val := Subtype.ext_iff
  have hd (C : I) (u : (ZMod q)ˣ) : ∃ z : ℤ, (z : ℂ) = ∑ χ : D with T χ = C, χ u := by
    simpa only [hT] using exists_int_sum_characterGenerators C u
  choose w hw using hd
  have hr (C : I) : characterGeneratorReading b C =
      ∑ u : (ZMod q)ˣ, (w C u : ℂ) * Real.unitClassConstant q b u := by
    simp_rw [hw, sum_mul]
    rw [sum_comm]
    simp only [characterGeneratorReading, hT]
    apply sum_congr rfl
    intro χ _
    exact tsum_comp_coprimePrimeUnit_div_pow (q := q) hb (fun u ↦ χ u)
  rw [CharacterGeneratorRank, Fintype.linearIndependent_iff]
  intro c hc
  let a (u : (ZMod q)ˣ) : ℚ := ∑ C : I, c C * (w C u : ℚ)
  have ha (u : (ZMod q)ˣ) : a u = 0 := by
    apply (Fintype.linearIndependent_iff.mp (H.linearIndependent_rat_unitClassConstant hb)) a _ u
    apply Complex.ofReal_injective
    rw [show Complex.ofReal (∑ u, a u • Real.unitClassConstant q b u) =
      ∑ C : I, c C • characterGeneratorReading b C by
        simp only [hr, a, Rat.smul_def, Complex.ofReal_sum, Complex.ofReal_mul,
          Complex.ofReal_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, mul_sum,
          sum_mul, mul_assoc]
        exact sum_comm]
    exact hc
  let v (χ : D) (u : (ZMod q)ˣ) := χ u
  have hl : LinearIndependent ℂ v := by
    have hv : v = (fun m : (ZMod q)ˣ →* ℂ ↦ (m : (ZMod q)ˣ → ℂ)) ∘ unitsMonoidHom := by
      funext χ u
      exact (unitsMonoidHom_apply _ _).symm
    rw [hv]
    exact (linearIndependent_monoidHom (ZMod q)ˣ ℂ).comp _ unitsMonoidHom_injective
  have hz : ∑ χ : D, (c (T χ) : ℂ) • v χ = 0 := by
    ext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    calc
      _ = ∑ C : I, ∑ χ : D with T χ = C, (c C : ℂ) * v χ u := by
        rw [← sum_fiberwise_of_maps_to (g := T) (t := univ)
          (fun _ _ ↦ mem_univ _) (fun χ ↦ (c (T χ) : ℂ) * v χ u)]
        apply sum_congr rfl
        intro C _
        apply sum_congr rfl
        intro χ hχ
        rw [(mem_filter.mp hχ).2]
      _ = (a u : ℂ) := by simp [a, v, ← mul_sum, ← hw]
      _ = 0 := by rw [ha, Rat.cast_zero]
  rintro ⟨_, χ, rfl⟩
  exact_mod_cast Fintype.linearIndependent_iff.mp hl (fun χ ↦ (c (T χ) : ℂ)) hz χ

end RokickiConstant
