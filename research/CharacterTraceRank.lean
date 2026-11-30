/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterTraceTargets
import research.CharacterCyclotomicRestriction

/-! # Trace independence and actual numerical values of conjugate character powers -/

open Finset
namespace RokickiConstant

variable {K ι : Type*} [Field K] [CharZero K] {q b h : ℕ} [NeZero q] [NeZero h]
    [IsCyclotomicExtension {h} ℚ K]

omit [NeZero h] in
/-- Trace weights in a basis are the rational coordinates in its trace-dual basis. -/
theorem ShiuHypothesis.characterTraceRank [Finite ι] (H : ShiuHypothesis q) (hb : 2≤b)
    (hh : 1<h) (ψ : DirichletCharacter K q) (hψ : orderOf ψ=h) (e : Module.Basis ι ℚ K) :
    LinearIndependent ℚ (characterTracesWithOne e ψ b) := by
  classical
  let := Fintype.ofFinite ι
  let := IsCyclotomicExtension.finiteDimensional {h} ℚ K
  have hi := H.characterCoordinateRank hb hh ψ hψ e.traceDual
  have he : characterTracesWithOne e ψ b = characterCoordinatesWithOne e.traceDual ψ b := by
    funext j
    cases j with
    | none => rfl
    | some i =>
      simp [characterTracesWithOne,characterTraceReading,characterCoordinatesWithOne,
        Algebra.traceForm_apply,mul_comm]
  exact he ▸ hi

/-- The field automorphism indexed by t raises every hth root to its tth power. -/
theorem characterTraceAutomorphism_apply_root (t : (ZMod h)ˣ) {x : K} (hx : x^h=1) :
    characterTraceAutomorphism K h t x = x^(t:ZMod h).val := by
  let ζ := IsCyclotomicExtension.zeta h ℚ K
  have hζ : IsPrimitiveRoot ζ h := IsCyclotomicExtension.zeta_spec h ℚ K
  obtain ⟨j,_,hj⟩ := hζ.eq_pow_of_pow_eq_one hx
  let E := IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos h))
  have hroot := (hζ.autToPow_spec ℚ (E.symm t)).symm
  change E.symm t ζ = ζ ^ (E (E.symm t) : ZMod h).val at hroot
  rw [E.apply_symm_apply] at hroot
  change E.symm t x = x^(t:ZMod h).val
  rw [← hj,map_pow,hroot,pow_right_comm]

/-- The real trace reading equals the stated weighted sum of actual complex series.
Only the finite character coefficients are acted on by field embeddings. -/
theorem characterTraceReading_eq_weightedPowers (ιK : K →ₐ[ℚ] ℂ) (β : K)
    (ψ : DirichletCharacter K q) (χ : DirichletCharacter ℂ q) (hψ : orderOf ψ=h)
    (hχ : ∀ u : (ZMod q)ˣ, ιK (ψ u)=χ u) (hb : 2≤b) :
    (characterTraceReading β ψ b : ℂ) = characterWeightedPowers h ιK β χ b := by
  classical
  let := IsCyclotomicExtension.finiteDimensional {h} ℚ K
  let := IsCyclotomicExtension.isGalois {h} ℚ K
  let E := IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos h))
  have hd (u : (ZMod q)ˣ) : (Algebra.trace ℚ K (β*ψ u):ℂ) =
      ∑ t : (ZMod h)ˣ, ιK (characterTraceAutomorphism K h t β)*(χ^(t:ZMod h).val) u := by
    have hx : ψ u ^ h = 1 := by
      rw [← MulChar.pow_apply_coe,← hψ,pow_orderOf_eq_one,MulChar.one_apply_coe]
    have ht := congrArg ιK (trace_eq_sum_automorphisms (K:=ℚ) (β*ψ u))
    rw [map_sum] at ht
    calc
      _ = ∑ σ : K ≃ₐ[ℚ] K, ιK (σ (β*ψ u)) := by simpa using ht
      _ = ∑ t : (ZMod h)ˣ, ιK (E.symm t (β*ψ u)) := by
        exact Fintype.sum_equiv E.toEquiv _ _ (fun σ ↦ by simp)
      _ = _ := by
        apply sum_congr rfl
        intro t _
        change ιK (characterTraceAutomorphism K h t (β*ψ u)) = _
        rw [map_mul,map_mul,characterTraceAutomorphism_apply_root t hx,map_pow,hχ,
          MulChar.pow_apply_coe]
  rw [characterTraceReading,Real.weightedResidueConstant_eq_sum hb,Complex.ofReal_sum,
    characterWeightedPowers]
  simp only [Complex.ofReal_mul,Complex.ofReal_ratCast,hd,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [complexCharacterReading,tsum_comp_coprimePrimeUnit_div_pow (q:=q) hb
    (fun u ↦ (χ^(t:ZMod h).val) u),mul_sum]
  apply sum_congr rfl
  intro u _
  ring


/-- The weighted complex-value family itself is independent together with one. -/
theorem ShiuHypothesis.weightedCharacterPowers_independent [Finite ι] (H : ShiuHypothesis q)
    (hh : 1<h) (hb : 2≤b) (ιK : K →ₐ[ℚ] ℂ) (ψ : DirichletCharacter K q)
    (χ : DirichletCharacter ℂ q) (hψ : orderOf ψ=h) (hχ : ∀ u : (ZMod q)ˣ, ιK (ψ u)=χ u)
    (e : Module.Basis ι ℚ K) :
    LinearIndependent ℚ (fun j : Option ι ↦ j.elim (1:ℂ)
      (fun i ↦ characterWeightedPowers h ιK (e i) χ b)) := by
  let F := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hi := (H.characterTraceRank hb hh ψ hψ e).map' F.toLinearMap
    (LinearMap.ker_eq_bot_of_injective F.injective)
  have heq : (F.toLinearMap ∘ characterTracesWithOne e ψ b) = fun j : Option ι ↦
      j.elim (1:ℂ) (fun i ↦ characterWeightedPowers h ιK (e i) χ b) := by
    funext j
    cases j with
    | none => simp [F,characterTracesWithOne]
    | some i => exact characterTraceReading_eq_weightedPowers ιK (e i) ψ χ hψ hχ hb
  rw [← heq]
  exact hi

/-- The primitive powers cannot all have their numerical readings in the embedded cyclotomic
field: this would put one plus its degree many independent rational vectors in that field. -/
theorem ShiuHypothesis.exists_primitivePower_reading_outside_field (H : ShiuHypothesis q)
    (hh : 1<h) (hb : 2≤b) (ιK : K →ₐ[ℚ] ℂ) (ψ : DirichletCharacter K q)
    (χ : DirichletCharacter ℂ q) (hψ : orderOf ψ=h) (hχ : ∀ u : (ZMod q)ˣ, ιK (ψ u)=χ u) :
    ∃ t : (ZMod h)ˣ, complexCharacterReading (χ^(t:ZMod h).val) b ∉ Set.range ιK := by
  classical
  let := IsCyclotomicExtension.finiteDimensional {h} ℚ K
  let e := Module.finBasis ℚ K
  by_contra! ha
  choose v hv using ha
  let f (j : Option (Fin (Module.finrank ℚ K))) : K := j.elim 1 fun i ↦
    ∑ t : (ZMod h)ˣ, characterTraceAutomorphism K h t (e i) * v t
  have hi := H.weightedCharacterPowers_independent hh hb ιK ψ χ hψ hχ e
  have heq : (ιK.toLinearMap ∘ f) = fun j : Option (Fin (Module.finrank ℚ K)) ↦
      j.elim (1:ℂ) (fun i ↦ characterWeightedPowers h ιK (e i) χ b) := by
    funext j
    cases j with
    | none => simp [f]
    | some i => simp [f,characterWeightedPowers,hv]
  have hmap : LinearIndependent ℚ (ιK.toLinearMap ∘ f) := heq ▸ hi
  have hle := (hmap.of_comp ιK.toLinearMap).fintype_card_le_finrank
  simp at hle

end RokickiConstant
