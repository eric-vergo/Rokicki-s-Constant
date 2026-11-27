/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CommonModulusQuadraticTargets
import research.CommonModulusTransfer

/-! # Native signed prime readings at different moduli -/

open Finset

namespace RokickiConstant

/-- Rational character values on units are signs. -/
theorem ratCharacter_apply_unit_eq_one_or_neg_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℚ q) (u : (ZMod q)ˣ) : χ u = 1 ∨ χ u = -1 := by
  have h : χ u ^ orderOf χ = 1 := by
    rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  have hnorm : |χ u| = 1 := (abs_pow_eq_one _ χ.orderOf_pos.ne').mp (by rw [h, abs_one])
  by_cases hu : 0 ≤ χ u
  · exact Or.inl (by rwa [abs_of_nonneg hu] at hnorm)
  · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge hu)] at hnorm; linarith)

/-- Lifts of distinct primitive characters remain distinct at any common nonzero level. -/
theorem primitive_changeLevel_family_injective {ι : Type*} {q : ι → ℕ}
    {Q : ℕ} [NeZero Q] {χ : ∀ i, DirichletCharacter ℚ (q i)} (hq : ∀ i, q i ∣ Q)
    (hprim : ∀ i, (χ i).IsPrimitive)
    (hinj : Function.Injective
      (fun i ↦ (⟨q i, χ i⟩ : Σ p : ℕ, DirichletCharacter ℚ p))) :
    Function.Injective (fun i ↦ DirichletCharacter.changeLevel (hq i) (χ i)) := by
  intro i j hij
  apply hinj
  have h := congrArg (fun c : DirichletCharacter ℚ Q ↦ c.conductor) hij
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
    hprim i, hprim j] at h
  have hs (p p' : ℕ) (hp : p = p') (dp : p ∣ Q) (dp' : p' ∣ Q)
      (a : DirichletCharacter ℚ p) (a' : DirichletCharacter ℚ p')
      (he : DirichletCharacter.changeLevel dp a = DirichletCharacter.changeLevel dp' a') :
      (⟨p, a⟩ : Σ m : ℕ, DirichletCharacter ℚ m) = ⟨p', a'⟩ := by
    subst p'
    exact congrArg (Sigma.mk p) (DirichletCharacter.changeLevel_injective dp he)
  exact hs _ _ h _ _ _ _ hij

variable {ι : Type*} [Finite ι] {q : ι → ℕ} [∀ i, NeZero (q i)] {Q b : ℕ} [NeZero Q]
  {χ : ∀ i, DirichletCharacter ℚ (q i)}

/-- The transfer to a common modulus retains every native reading's rational prefix
and nonzero geometric scaling, so it preserves the joint rank with one. -/
theorem ShiuHypothesis.commonModulusQuadratic_of_transfer (H : ShiuHypothesis Q) (hb : 2 ≤ b)
    (hq : ∀ i, q i ∣ Q) (hprim : ∀ i, (χ i).IsPrimitive) (hne : ∀ i, χ i ≠ 1)
    (hinj : Function.Injective
      (fun i ↦ (⟨q i, χ i⟩ : Σ p : ℕ, DirichletCharacter ℚ p)))
    (htransfer : ∀ i, CommonModulusTransfer (hq i) b (fun u ↦ χ i u)) :
    NativeQuadraticRank q χ b := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let C (i : ι) := DirichletCharacter.changeLevel (hq i) (χ i)
  let T (j : Option ι) : DirichletCharacter ℚ Q := j.elim 1 C
  have hinjT : Function.Injective T := by
    intro i j hij
    cases i <;> cases j
    · rfl
    · exact ((hne _) ((DirichletCharacter.changeLevel_eq_one_iff _).mp hij.symm)).elim
    · exact ((hne _) ((DirichletCharacter.changeLevel_eq_one_iff _).mp hij)).elim
    · exact congrArg some (primitive_changeLevel_family_injective hq hprim hinj hij)
  have hl : LinearIndependent ℚ (fun j : Option ι ↦ fun u : (ZMod Q)ˣ ↦ T j u) := by
    have he : (fun j : Option ι ↦ fun u : (ZMod Q)ˣ ↦ T j u) =
        (fun m : (ZMod Q)ˣ →* ℚ ↦ (m : (ZMod Q)ˣ → ℚ)) ∘ (unitsMonoidHom ∘ T) := by
      funext j u
      exact (unitsMonoidHom_apply _ _).symm
    rw [he]
    exact (linearIndependent_monoidHom (ZMod Q)ˣ ℚ).comp _ (unitsMonoidHom_injective.comp hinjT)
  let w (i : ι) (u : (ZMod Q)ˣ) : ℚ := C i u
  let s (i : ι) : ℚ := 1 / b ^ exceptionalPrimeCount (q i) Q
  let r (i : ι) : ℚ := nativePrimePrefix (q i) b (commonCutCount (q i) Q) (fun u ↦ χ i u) -
    s i * nativePrimePrefix Q b (commonCutCount Q Q) (w i)
  have hW (i : ι) : (fun u : (ZMod (q i))ˣ ↦ χ i u) ∘ ZMod.unitsMap (hq i) = w i := by
    funext u
    change χ i (ZMod.unitsMap (hq i) u : (ZMod (q i))ˣ) = (C i) u
    dsimp only [C]
    rw [DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe,
      MonoidHom.comp_apply, MulChar.coe_toUnitHom]
  have hread (i : ι) : Real.weightedResidueConstant (q i) b (fun u ↦ χ i u) =
      (r i : ℝ) + (s i : ℝ) * Real.weightedResidueConstant Q b (w i) := by
    have ht := htransfer i
    unfold CommonModulusTransfer at ht
    simpa only [hW, r, s] using ht
  rw [NativeQuadraticRank, Fintype.linearIndependent_iff]
  intro f hf
  rw [Fintype.sum_option] at hf
  simp only [Option.elim, Rat.smul_def, mul_one] at hf
  let R : ℚ := f none + ∑ i, f (some i) * r i
  let W (u : (ZMod Q)ˣ) : ℚ := ∑ i, (f (some i) * s i) * w i u
  have hc : (R : ℝ) + ∑ u, (W u : ℝ) * Real.unitClassConstant Q b u = 0 := by
    have hs : (∑ i, (f (some i) : ℝ) * ((s i : ℝ) * Real.weightedResidueConstant Q b (w i))) =
        ∑ u, (W u : ℝ) * Real.unitClassConstant Q b u := by
      simp only [Real.weightedResidueConstant_eq_sum hb, W, Rat.cast_sum, Rat.cast_mul,
        sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    have hR : (R : ℝ) = (f none : ℝ) + ∑ i, (f (some i) : ℝ) * (r i : ℝ) := by simp [R]
    rw [hR, ← hs]
    simpa only [hread, mul_add, sum_add_distrib, add_assoc] using hf
  obtain ⟨t, ht, ht0⟩ := (H.ratCast_add_sum_mul_unitClassConstant_eq_zero_iff hb R W).mp hc
  let g (j : Option ι) : ℚ := j.elim (-t) (fun i ↦ f (some i) * s i)
  have hlin : ∑ j, g j • (fun u : (ZMod Q)ˣ ↦ T j u) = 0 := by
    ext u
    rw [Fintype.sum_option]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      g, T, Option.elim, MulChar.one_apply_coe, mul_one]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change -t + W u = 0
    rw [ht u, neg_add_cancel]
  have hg := Fintype.linearIndependent_iff.mp hl g hlin
  have hzero (i : ι) : f (some i) = 0 := by
    have hs : s i ≠ 0 := by dsimp [s]; positivity
    exact (mul_eq_zero.mp (hg (some i))).resolve_right hs
  have htt : t = 0 := by have he := hg none; simpa [g] using he
  rintro (_ | i)
  · simpa [R, hzero, htt] using ht0
  · exact hzero i

/-- Joint independence with one for distinct primitive nonprincipal rational characters
at their native moduli, from the run theorem at a common multiple. -/
theorem ShiuHypothesis.commonModulusQuadratic (H : ShiuHypothesis Q) (hb : 2 ≤ b)
    (hq : ∀ i, q i ∣ Q) (hprim : ∀ i, (χ i).IsPrimitive) (hne : ∀ i, χ i ≠ 1)
    (hinj : Function.Injective
      (fun i ↦ (⟨q i, χ i⟩ : Σ p : ℕ, DirichletCharacter ℚ p))) :
    NativeQuadraticRank q χ b :=
  H.commonModulusQuadratic_of_transfer hb hq hprim hne hinj fun i ↦
    commonModulusTransfer (hq i) hb (fun u ↦ χ i u)

end RokickiConstant

#print axioms RokickiConstant.primitive_changeLevel_family_injective
#print axioms RokickiConstant.ShiuHypothesis.commonModulusQuadratic
