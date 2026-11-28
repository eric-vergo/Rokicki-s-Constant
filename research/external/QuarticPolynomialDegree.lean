/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.QuarticExplicitRadicals
import research.external.QuarticLocalPolynomial

/-! # Absolute degree of the splitting field of the mixed polynomial -/

open Polynomial IntermediateField
namespace RokickiConstant.QuarticNonresidue

private theorem gaussian_omega_primitive :
    IsPrimitiveRoot (QuadraticAlgebra.omega : GaussianRat) 4 := by
  let i : GaussianRat := QuadraticAlgebra.omega
  have hre : (1 : GaussianRat).re = 1 := rfl
  have him : (1 : GaussianRat).im = 0 := rfl
  have hi : i^2 = -1 := by ext <;> norm_num [i,pow_two,QuadraticAlgebra.omega,hre,him]
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · change i^4 = 1
    rw [show 4=2*2 by decide, pow_mul,hi]
    norm_num
  · intro j hlo hhi h
    have e := congrArg QuadraticAlgebra.re h
    interval_cases j <;> norm_num [QuadraticAlgebra.omega,pow_succ,hre] at e

theorem mixedPolynomial_monic' (R : Type*) [CommRing R] [Nontrivial R]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℕ) (q : κ → ℕ) :
    (mixedPolynomial R p q).Monic :=
  ((((cyclotomic.monic 4 R).mul (monic_X_pow_sub_C _ (by decide : 4 ≠ 0))).mul
    (monic_prod_of_monic _ _ (fun i _ ↦ monic_X_pow_sub_C _ (by decide : 4 ≠ 0)))).mul
    (monic_prod_of_monic _ _ (fun j _ ↦ monic_X_pow_sub_C _ (by decide : 2 ≠ 0))))

variable {Ω : Type} [Field Ω] [Algebra GaussianRat Ω]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem mixed_splits_in (p : ι → ℕ) (q : κ → ℕ) (a₀ : Ω) (a : ι → Ω) (b : κ → Ω)
    (h₀ : a₀^4 = 2) (ha : ∀ i, (a i)^4 = p i) (hb : ∀ j, (b j)^2 = q j) :
    (mixedPolynomial Ω p q).Splits := by
  have hz := gaussian_omega_primitive.map_of_injective (algebraMap GaussianRat Ω).injective
  have hz2 : IsPrimitiveRoot ((algebraMap GaussianRat Ω QuadraticAlgebra.omega)^2) 2 := by
    simpa using hz.pow_of_dvd (by decide : 2 ≠ 0) (by decide : 2 ∣ 4)
  have hc := (X_pow_sub_one_splits hz).of_dvd (X_pow_sub_C_ne_zero (by decide) (1:Ω))
    (cyclotomic.dvd_X_pow_sub_one 4 Ω)
  exact ((hc.mul (X_pow_sub_C_splits_of_isPrimitiveRoot hz h₀)).mul
    (Polynomial.Splits.prod (fun i _ ↦ X_pow_sub_C_splits_of_isPrimitiveRoot hz (ha i)))).mul
    (Polynomial.Splits.prod (fun j _ ↦ X_pow_sub_C_splits_of_isPrimitiveRoot hz2 (hb j)))

variable [Algebra ℚ Ω] [IsScalarTower ℚ GaussianRat Ω]

/-- The field of explicit radicals over the Gaussian rationals is the splitting field
over ℚ of the polynomial used in the prime tests. -/
theorem explicit_isSplittingField (p : ι → ℕ) (q : κ → ℕ) (a₀ : Ω) (a : ι → Ω) (b : κ → Ω)
    (h₀ : a₀^4 = 2) (ha : ∀ i, (a i)^4 = p i) (hb : ∀ j, (b j)^2 = q j) :
    IsSplittingField ℚ ↥(adjoin GaussianRat (Set.range (Option.elim · a₀ a)) ⊔
      adjoin GaussianRat (Set.range b)) (mixedPolynomial ℚ p q) := by
  classical
  let _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  let L := adjoin GaussianRat (Set.range (fun i : Option ι ↦ i.elim a₀ a)) ⊔
    adjoin GaussianRat (Set.range b)
  let f := mixedPolynomial ℚ p q
  let M := adjoin ℚ (f.rootSet Ω)
  have hfull (i : Option ι) : i.elim a₀ a ∈ L :=
    le_sup_left (α := IntermediateField GaussianRat Ω) (subset_adjoin _ _ (Set.mem_range_self i))
  have htwo (j : κ) : b j ∈ L :=
    le_sup_right (α := IntermediateField GaussianRat Ω) (subset_adjoin _ _ (Set.mem_range_self j))
  have spl : (f.map (algebraMap ℚ L)).Splits := by
    rw [show f.map (algebraMap ℚ L) = mixedPolynomial L p q from mixedPolynomial_map ..]
    apply mixed_splits_in p q (⟨a₀,hfull none⟩ : L)
      (fun i ↦ (⟨a i,hfull (some i)⟩ : L)) (fun j ↦ (⟨b j,htwo j⟩ : L))
    · exact Subtype.ext h₀
    · exact fun i ↦ Subtype.ext (ha i)
    · exact fun j ↦ Subtype.ext (hb j)
  change IsSplittingField ℚ (L.restrictScalars ℚ) f
  have hAlg : (L.restrictScalars ℚ).algebra' = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hmapRat : @algebraMap ℚ (L.restrictScalars ℚ) _ _ (L.restrictScalars ℚ).algebra' =
      algebraMap ℚ L := Subsingleton.elim _ _
  rw [← hAlg]
  apply IntermediateField.isSplittingField_iff.mpr
  refine ⟨by rw [hmapRat]; exact spl,le_antisymm ?_ (adjoin_le_iff.mpr ?_)⟩
  · have root_mem {x : Ω} (h : (mixedPolynomial Ω p q).eval x = 0) : x ∈ M := by
      apply subset_adjoin
      rw [mem_rootSet_of_ne (mixedPolynomial_monic' ℚ p q).ne_zero]
      change eval₂ (algebraMap ℚ Ω) x f = 0
      rw [eval₂_eq_eval_map,show f.map (algebraMap ℚ Ω) = mixedPolynomial Ω p q from mixedPolynomial_map ..]
      exact h
    have hi : algebraMap GaussianRat Ω QuadraticAlgebra.omega ∈ M := by
      have hh := gaussian_omega_primitive.map_of_injective (algebraMap GaussianRat Ω).injective
      have hz := isRoot_cyclotomic_iff.mpr hh
      apply root_mem
      simp [mixedPolynomial, eval_mul, show (cyclotomic 4 Ω).eval _ = 0 from hz]
    have hmap (x : GaussianRat) : algebraMap GaussianRat Ω x ∈ M := by
      have e : algebraMap ℚ GaussianRat x.re +
          algebraMap ℚ GaussianRat x.im * QuadraticAlgebra.omega = x := by
        ext <;> simp [QuadraticAlgebra.omega]
      rw [← e]
      simp only [map_add, map_mul,
        ← IsScalarTower.algebraMap_apply]
      exact M.add_mem (M.algebraMap_mem _) (M.mul_mem (M.algebraMap_mem _) hi)
    let MG : IntermediateField GaussianRat Ω := M.toSubfield.toIntermediateField hmap
    change L ≤ MG
    apply sup_le <;> apply adjoin_le_iff.mpr
    · rintro x ⟨i,rfl⟩
      cases i with
      | none => apply root_mem; simp [mixedPolynomial, h₀]
      | some i =>
        apply root_mem
        simp only [mixedPolynomial, eval_mul, eval_prod, eval_sub, eval_pow, eval_X, eval_C]
        have hz : ∏ j, ((a i)^4 - (p j : Ω)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ha,sub_self])
        simp [hz]
    · rintro x ⟨j,rfl⟩
      apply root_mem
      simp only [mixedPolynomial, eval_mul, eval_prod, eval_sub, eval_pow, eval_X, eval_C]
      have hz : ∏ i, ((b j)^2 - (q i : Ω)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hb,sub_self])
      simp [hz]
  · have hΩ := spl.map (algebraMap L Ω)
    rw [Polynomial.map_map] at hΩ
    have he : (algebraMap L Ω).comp (algebraMap ℚ L) = algebraMap ℚ Ω := Subsingleton.elim _ _
    rw [he] at hΩ
    exact (IntermediateField.splits_iff_mem (F := L.restrictScalars ℚ) hΩ).mp (by rw [hmapRat]; exact spl)

/-- The splitting-field degree over ℚ includes the Gaussian factor two and the
baseline fourth root of two, in addition to all the auxiliary tests. -/
theorem absolute_mixed_degree (p : ι → ℕ) (q : κ → ℕ)
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hinj : Function.Injective (Sum.elim (fun i : Option ι ↦ i.elim 2 p) q)) :
    Module.finrank ℚ (mixedPolynomial ℚ p q).SplittingField =
      8 * 4^Fintype.card ι * 2^Fintype.card κ := by
  classical
  let Ω := AlgebraicClosure GaussianRat
  let _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap GaussianRat Ω).injective
  let _ : Algebra ℚ Ω := DivisionRing.toRatAlgebra
  let _ : IsScalarTower ℚ GaussianRat Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨a₀,h₀⟩ := IsAlgClosed.exists_pow_nat_eq (2:Ω) (by decide : 0 < 4)
  choose a ha using fun i : ι ↦ IsAlgClosed.exists_pow_nat_eq (p i : Ω) (by decide : 0 < 4)
  choose b hb using fun j : κ ↦ IsAlgClosed.exists_pow_nat_eq (q j : Ω) (by decide : 0 < 2)
  let L := adjoin GaussianRat (Set.range (fun i : Option ι ↦ i.elim a₀ a)) ⊔
    adjoin GaussianRat (Set.range b)
  let _ : IsSplittingField ℚ L (mixedPolynomial ℚ p q) := explicit_isSplittingField p q a₀ a b h₀ ha hb
  have hdeg := (IsSplittingField.algEquiv L (mixedPolynomial ℚ p q)).toLinearEquiv.finrank_eq
  rw [← hdeg, ← Module.finrank_mul_finrank ℚ GaussianRat L]
  have hprim : ∀ i, (Sum.elim (fun i : Option ι ↦ i.elim 2 p) q i).Prime := by
    rintro (i|j)
    · cases i with
      | none => exact Nat.prime_two
      | some i => exact hp i
    · exact hq j
  have hd := explicit_mixed_radical_degree _ hprim hinj (fun i : Option ι ↦ i.elim a₀ a) b
    (by intro i; cases i with
        | none => simpa [map_ofNat] using h₀
        | some i => simpa using ha i)
    (by intro j; simpa using hb j)
  change Module.finrank ℚ GaussianRat * Module.finrank GaussianRat ↥(adjoin GaussianRat _ ⊔ adjoin GaussianRat _) = _
  rw [hd]
  have hG : Module.finrank ℚ GaussianRat = 2 := by
    convert QuadraticAlgebra.finrank_eq_two (R := ℚ) (a := (-1:ℚ)) (b := 0) using 1
  rw [hG,Fintype.card_option,pow_succ]
  ring

end RokickiConstant.QuarticNonresidue
