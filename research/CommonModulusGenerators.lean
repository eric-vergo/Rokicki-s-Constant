/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CommonModulusGeneratorTargets
import research.CommonModulusTransfer
import research.CharacterSubgroupRank

/-! # Native generator readings and their lifts to a common modulus -/

open Finset
namespace RokickiConstant

variable {q Q b : ℕ} [NeZero q] [NeZero Q]

private noncomputable def generatorWeight (C : CharacterCyclicSubgroup q) (u : (ZMod q)ˣ) : ℤ :=
  (exists_int_sum_characterGenerators C u).choose

omit [NeZero q] in
open Classical in
private theorem generatorWeight_spec (C : CharacterCyclicSubgroup q) (u : (ZMod q)ˣ) :
    (generatorWeight C u : ℂ) = ∑ χ : DirichletCharacter ℂ q with Subgroup.zpowers χ = C.val,
      χ u := (exists_int_sum_characterGenerators C u).choose_spec

private theorem generatorReading_eq (hb : 2 ≤ b) (C : CharacterCyclicSubgroup q) :
    characterGeneratorReading b C =
      ((Real.weightedResidueConstant q b (fun u ↦ (generatorWeight C u : ℚ)) : ℝ) : ℂ) := by
  classical
  rw [Real.weightedResidueConstant_eq_sum hb, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, Rat.cast_intCast, Complex.ofReal_intCast, generatorWeight_spec,
    sum_mul]
  conv_rhs => rw [sum_comm]
  unfold characterGeneratorReading
  apply sum_congr rfl
  intro χ _
  exact tsum_comp_coprimePrimeUnit_div_pow (q := q) hb (fun u ↦ χ u)

omit [NeZero q] in
private theorem generatorWeight_lift (h : q ∣ Q) (C : CharacterCyclicSubgroup q) (u : (ZMod Q)ˣ) :
    generatorWeight C (ZMod.unitsMap h u) = generatorWeight (liftCharacterSubgroup h C) u := by
  classical
  let f := DirichletCharacter.changeLevel (R := ℂ) h
  have hf := DirichletCharacter.changeLevel_injective (R := ℂ) h
  apply Int.cast_injective (α := ℂ)
  rw [generatorWeight_spec, generatorWeight_spec]
  apply sum_bij (fun χ _ ↦ f χ)
  · intro χ hχ
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change Subgroup.zpowers (f χ) = C.val.map f
    rw [← MonoidHom.map_zpowers, (mem_filter.mp hχ).2]
  · exact fun _ _ _ _ he ↦ hf he
  · intro ψ hψ
    have he := (mem_filter.mp hψ).2
    change Subgroup.zpowers ψ = C.val.map f at he
    have hm : ψ ∈ C.val.map f := he ▸ Subgroup.mem_zpowers ψ
    obtain ⟨χ, -, rfl⟩ := hm
    refine ⟨χ, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    exact Subgroup.map_injective (f := f) hf ((MonoidHom.map_zpowers f χ).trans he)
  · intro χ _
    change χ (ZMod.unitsMap h u : (ZMod q)ˣ) = DirichletCharacter.changeLevel h χ u
    rw [DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      MulChar.coe_toUnitHom]

/-- A lift preserves the complete generator orbit and its integer digit weights. Thus the
native generator reading differs from its scaled common-level reading by a rational prefix. -/
theorem nativeGeneratorTransfer (hq : q ∣ Q) (hb : 2 ≤ b) (C : CharacterCyclicSubgroup q) :
    NativeGeneratorTransfer hq b C := by
  let w (u : (ZMod q)ˣ) : ℚ := generatorWeight C u
  have hW : (w ∘ ZMod.unitsMap hq) =
      fun u ↦ (generatorWeight (liftCharacterSubgroup hq C) u : ℚ) := by
    funext u
    exact congrArg Int.cast (generatorWeight_lift hq C u)
  have H := commonModulusTransfer hq hb w
  dsimp only [CommonModulusTransfer] at H
  refine ⟨nativePrimePrefix q b (commonCutCount q Q) w -
    1 / (b : ℚ) ^ exceptionalPrimeCount q Q *
      nativePrimePrefix Q b (commonCutCount Q Q) (w ∘ ZMod.unitsMap hq), ?_⟩
  rw [generatorReading_eq hb C, generatorReading_eq hb (liftCharacterSubgroup hq C)]
  apply_fun ((↑) : ℝ → ℂ) at H
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast] at H
  simpa only [← hW] using H

private theorem rational_sum_iff_off_principal {I : Type*} [Fintype I]
    (v : I → ℂ) (h : LinearIndependent ℚ v) (j : I) (z : ℚ) (hz : z ≠ 0)
    (hj : v j = (z : ℂ)) (a : I → ℚ) :
    (∃ r : ℚ, (∑ i, (a i : ℂ) * v i) = r) ↔ ∀ i, i ≠ j → a i = 0 := by
  classical
  constructor
  · rintro ⟨r, hr⟩
    let t (i : I) : ℚ := if i = j then r / z else 0
    have ht : ∑ i : I, t i • v i = (r : ℂ) := by
      rw [sum_eq_single j]
      · simp [t, Rat.smul_def, hj, hz]
      · intro i _ hi
        simp [t, hi]
      · simp
    have hd : ∑ i, (a i - t i) • v i = 0 := by
      simp only [sub_smul, sum_sub_distrib, ht]
      simp only [Rat.smul_def, hr, sub_self]
    intro i hi
    simpa [t, hi] using Fintype.linearIndependent_iff.mp h (fun i ↦ a i - t i) hd i
  · intro ha
    refine ⟨a j * z, ?_⟩
    rw [sum_eq_single j, hj, Rat.cast_mul]
    · intro i _ hi
      simp [ha i hi]
    · simp

open Classical in
/-- Rationality of any finite rational combination of generator readings at their native
moduli is equivalent to cancellation separately on each nontrivial lifted cyclic subgroup. -/
theorem ShiuHypothesis.exists_sum_nativeGeneratorReading_eq_ratCast_iff {ι : Type*} [Fintype ι]
    {q : ι → ℕ} [∀ i, NeZero (q i)] (H : ShiuHypothesis Q) (hq : ∀ i, q i ∣ Q) (hb : 2 ≤ b)
    (C : ∀ i, CharacterCyclicSubgroup (q i)) (c : ι → ℚ) :
    (∃ r : ℚ, (∑ i, (c i : ℂ) * characterGeneratorReading b (C i)) = r) ↔
    ∀ S : CharacterCyclicSubgroup Q, S.val ≠ ⊥ →
      (∑ i with (liftCharacterSubgroup (hq i) (C i)).val = S.val,
        c i / b ^ exceptionalPrimeCount (q i) Q) = 0 := by
  classical
  let I := CharacterCyclicSubgroup Q
  let : Finite I := (Set.finite_range (Subgroup.zpowers (G := DirichletCharacter ℂ Q))).to_subtype
  let : Fintype I := Fintype.ofFinite I
  let j : I := ⟨⊥, 1, Subgroup.zpowers_eq_bot.mpr rfl⟩
  let L (i : ι) : I := liftCharacterSubgroup (hq i) (C i)
  let k (i : ι) : ℚ := c i / b ^ exceptionalPrimeCount (q i) Q
  let a (S : I) := ∑ i with L i = S, k i
  choose r hr using (fun i ↦ nativeGeneratorTransfer (hq i) hb (C i))
  let R := ∑ i, c i * r i
  have hv : (∑ i, (c i : ℂ) * characterGeneratorReading b (C i)) =
      (R : ℂ) + ∑ S : I, (a S : ℂ) * characterGeneratorReading b S := by
    simp_rw [hr, mul_add]
    rw [sum_add_distrib]
    congr 1
    · simp [R]
    · rw [← sum_fiberwise_of_maps_to (g := L) (t := univ) (fun _ _ ↦ mem_univ _)
        (fun i ↦ (c i : ℂ) * (((1 / (b : ℚ) ^ exceptionalPrimeCount (q i) Q : ℚ) : ℂ) *
          characterGeneratorReading b (L i)))]
      apply sum_congr rfl
      intro S _
      simp only [a, Rat.cast_sum, sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
      simp [k, div_eq_mul_inv, mul_assoc]
  have hvj : characterGeneratorReading b j = ((1 / (b - 1) : ℚ) : ℂ) := by
    rw [characterGeneratorReading_trivial hb]
    push_cast
    rfl
  have hb' : (b : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : b ≠ 1))
  have hclass := rational_sum_iff_off_principal (characterGeneratorReading b)
    (H.characterGeneratorRank hb) j (1 / (b - 1)) (by simp [hb']) hvj a
  rw [hv]
  have he (S : I) : S.val ≠ ⊥ ↔ S ≠ j := by
    change S.val ≠ j.val ↔ S ≠ j
    exact not_congr Subtype.ext_iff.symm
  have hm (i : ι) (S : I) : (liftCharacterSubgroup (hq i) (C i)).val = S.val ↔ L i = S := by
    change (L i).val = S.val ↔ L i = S
    exact Subtype.ext_iff.symm
  simp_rw [he, hm]
  change _ ↔ ∀ S : I, S ≠ j → a S = 0
  rw [← hclass]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s - R, by rw [Rat.cast_sub, ← hs]; ring⟩
  · rintro ⟨s, hs⟩
    exact ⟨R + s, by rw [hs, Rat.cast_add]⟩

end RokickiConstant
