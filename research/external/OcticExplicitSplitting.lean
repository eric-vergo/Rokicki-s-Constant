/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.OcticTestPolynomial
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! # The canonical splitting polynomial for arbitrary mixed octic tests -/

open Polynomial IntermediateField Erdos980
namespace RokickiConstant.DyadicNonresidue

local notation "K₈" => CyclotomicField 8 ℚ

private theorem test_splits_of_roots {F : Type*} [Field F] [CharZero F]
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) (he : ∀ i, e i ≤ 3)
    {z b : F} (hz : IsPrimitiveRoot z 8) (hb : b^8 = 2)
    (a : ι → F) (ha : ∀ i, (a i)^(2 ^ e i) = p i) :
    (testPolynomial F p e).Splits := by
  have hc : (cyclotomic 8 F).Splits := (X_pow_sub_one_splits hz).of_dvd
    (X_pow_sub_C_ne_zero (by decide : 0 < 8) (1 : F)) (cyclotomic.dvd_X_pow_sub_one 8 F)
  exact (hc.mul (X_pow_sub_C_splits_of_isPrimitiveRoot hz hb)).mul
    (Polynomial.Splits.prod (fun i _ ↦ X_pow_sub_C_splits_of_isPrimitiveRoot
      (primitiveRoot_dyadic_of_eighth hz (he i)) (ha i)))

set_option backward.isDefEq.respectTransparency false in
/-- Adjoining the actual roots to the eighth cyclotomic field gives a splitting
field over ℚ for the polynomial that imposes the corresponding prime-modulus tests. -/
theorem octic_explicit_isSplittingField {Ω : Type} [Field Ω] [Algebra K₈ Ω] [Algebra ℚ Ω]
    [IsScalarTower ℚ K₈ Ω] {ι : Type} [Fintype ι] (p e : ι → ℕ) (he : ∀ i, e i ≤ 3)
    (b : Ω) (hb : b^8 = 2) (a : ι → Ω) (ha : ∀ i, (a i)^(2^e i) = p i) :
    IsSplittingField ℚ ↥(adjoin K₈ (Set.range (fun i : Option ι ↦ i.elim b a)))
      (testPolynomial ℚ p e) := by
  classical
  let : Algebra ℚ K₈ := CyclotomicField.algebra 8 ℚ
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  let L := adjoin K₈ (Set.range (fun i : Option ι ↦ i.elim b a))
  let f := testPolynomial ℚ p e
  let M := adjoin ℚ (f.rootSet Ω)
  have hm (i : Option ι) : i.elim b a ∈ L := subset_adjoin _ _ (Set.mem_range_self i)
  have hz := IsCyclotomicExtension.zeta_spec 8 ℚ K₈
  have spl : (f.map (algebraMap ℚ L)).Splits := by
    rw [show f.map (algebraMap ℚ L) = testPolynomial L p e from testPolynomial_map ..]
    exact test_splits_of_roots p e he (hz.map_of_injective (algebraMap K₈ L).injective)
      (b := (⟨b,hm none⟩ : L)) (Subtype.ext hb) (fun i ↦ ⟨a i,hm (some i)⟩)
      (fun i ↦ Subtype.ext (ha i))
  have mem_root {y : Ω} (hy : (testPolynomial Ω p e).eval y = 0) : y ∈ M := by
    apply subset_adjoin ℚ (f.rootSet Ω)
    rw [mem_rootSet_of_ne (testPolynomial_monic ℚ p e).ne_zero]
    change eval₂ (algebraMap ℚ Ω) y f = 0
    rw [eval₂_eq_eval_map,show f.map (algebraMap ℚ Ω) = testPolynomial Ω p e from testPolynomial_map ..]
    exact hy
  have base_mem (x : K₈) : algebraMap K₈ Ω x ∈ M := by
    let emb := IsScalarTower.toAlgHom ℚ K₈ Ω
    have : IsSplittingField ℚ K₈ (cyclotomic 8 ℚ) :=
      IsCyclotomicExtension.splitting_field_cyclotomic 8 ℚ K₈
    have H : emb.range ≤ M.toSubalgebra := by
      rw [← IsSplittingField.adjoin_rootSet_eq_range K₈ (cyclotomic 8 ℚ) emb]
      apply Algebra.adjoin_le
      intro y hy
      have hh := (mem_rootSet_of_ne (cyclotomic.monic 8 ℚ).ne_zero).mp hy
      change eval₂ (algebraMap ℚ Ω) y (cyclotomic 8 ℚ) = 0 at hh
      rw [eval₂_eq_eval_map,map_cyclotomic] at hh
      apply mem_root
      simp [testPolynomial, hh]
    exact H ⟨x,rfl⟩
  change IsSplittingField ℚ (L.restrictScalars ℚ) f
  have hAlg : (L.restrictScalars ℚ).algebra' = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hmap : @algebraMap ℚ (L.restrictScalars ℚ) _ _ (L.restrictScalars ℚ).algebra' =
      algebraMap ℚ L := Subsingleton.elim _ _
  rw [← hAlg]; apply IntermediateField.isSplittingField_iff.mpr
  refine ⟨by rw [hmap]; exact spl, le_antisymm ?_ (adjoin_le_iff.mpr ?_)⟩
  · let MK := M.toSubfield.toIntermediateField base_mem
    change L ≤ MK
    apply adjoin_le_iff.mpr
    rintro y ⟨i,rfl⟩
    change i.elim b a ∈ M
    cases i with
    | none => apply mem_root; simp [testPolynomial,hb]
    | some j =>
      apply mem_root
      have hh : ∏ i, ((a j)^(2^e i) - (p i : Ω)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ha,sub_self])
      change (testPolynomial Ω p e).eval (a j) = 0
      simp only [testPolynomial, eval_mul, eval_prod, eval_sub, eval_pow, eval_X, eval_C, hh, mul_zero]
  · have hs := spl.map (algebraMap L Ω)
    rw [Polynomial.map_map] at hs
    have eq : (algebraMap L Ω).comp (algebraMap ℚ L) = algebraMap ℚ Ω := Subsingleton.elim _ _
    rw [eq] at hs
    exact (IntermediateField.splits_iff_mem (F := L.restrictScalars ℚ) hs).mp
      (by rw [hmap]; exact spl)

end RokickiConstant.DyadicNonresidue
