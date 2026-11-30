/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.TenthTestPolynomial
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! # The canonical splitting polynomial for arbitrary mixed tenth tests -/

open Polynomial IntermediateField Erdos980
namespace RokickiConstant.TenthNonresidue

local notation "K₁₀" => CyclotomicField 10 ℚ

private theorem test_splits_of_roots {F : Type*} [Field F] [CharZero F]
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10)
    {z b : F} (hz : IsPrimitiveRoot z 10) (hb : b^10 = 2)
    (a : ι → F) (ha : ∀ i, (a i)^(e i) = p i) :
    (testPolynomial F p e).Splits := by
  have hc : (cyclotomic 10 F).Splits := (X_pow_sub_one_splits hz).of_dvd
    (X_pow_sub_C_ne_zero (by decide : 0 < 10) (1 : F)) (cyclotomic.dvd_X_pow_sub_one 10 F)
  exact (hc.mul (X_pow_sub_C_splits_of_isPrimitiveRoot hz hb)).mul
    (Polynomial.Splits.prod (fun i _ ↦ X_pow_sub_C_splits_of_isPrimitiveRoot
      (primitiveRoot_of_divisor_ten hz (he i)) (ha i)))

set_option backward.isDefEq.respectTransparency false in
/-- Adjoining the actual roots to the tenth cyclotomic field gives a splitting
field over ℚ for the polynomial that imposes the corresponding prime-modulus tests. -/
theorem tenth_explicit_isSplittingField {Ω : Type} [Field Ω] [Algebra K₁₀ Ω] [Algebra ℚ Ω]
    [IsScalarTower ℚ K₁₀ Ω] {ι : Type} [Fintype ι] (p e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10)
    (b : Ω) (hb : b^10 = 2) (a : ι → Ω) (ha : ∀ i, (a i)^(e i) = p i) :
    IsSplittingField ℚ ↥(adjoin K₁₀ (Set.range (fun i : Option ι ↦ i.elim b a)))
      (testPolynomial ℚ p e) := by
  classical
  let : Algebra ℚ K₁₀ := CyclotomicField.algebra 10 ℚ
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  let L := adjoin K₁₀ (Set.range (fun i : Option ι ↦ i.elim b a))
  let f := testPolynomial ℚ p e
  let M := adjoin ℚ (f.rootSet Ω)
  have hm (i : Option ι) : i.elim b a ∈ L := subset_adjoin _ _ (Set.mem_range_self i)
  have hz := IsCyclotomicExtension.zeta_spec 10 ℚ K₁₀
  have spl : (f.map (algebraMap ℚ L)).Splits := by
    rw [show f.map (algebraMap ℚ L) = testPolynomial L p e from testPolynomial_map ..]
    exact test_splits_of_roots p e he (hz.map_of_injective (algebraMap K₁₀ L).injective)
      (b := (⟨b,hm none⟩ : L)) (Subtype.ext hb) (fun i ↦ ⟨a i,hm (some i)⟩)
      (fun i ↦ Subtype.ext (ha i))
  have mem_root {y : Ω} (hy : (testPolynomial Ω p e).eval y = 0) : y ∈ M := by
    apply subset_adjoin ℚ (f.rootSet Ω)
    rw [mem_rootSet_of_ne (testPolynomial_monic ℚ p e).ne_zero]
    change eval₂ (algebraMap ℚ Ω) y f = 0
    rw [eval₂_eq_eval_map,show f.map (algebraMap ℚ Ω) = testPolynomial Ω p e from testPolynomial_map ..]
    exact hy
  have base_mem (x : K₁₀) : algebraMap K₁₀ Ω x ∈ M := by
    let emb := IsScalarTower.toAlgHom ℚ K₁₀ Ω
    have : IsSplittingField ℚ K₁₀ (cyclotomic 10 ℚ) :=
      IsCyclotomicExtension.splitting_field_cyclotomic 10 ℚ K₁₀
    have H : emb.range ≤ M.toSubalgebra := by
      rw [← IsSplittingField.adjoin_rootSet_eq_range K₁₀ (cyclotomic 10 ℚ) emb]
      apply Algebra.adjoin_le
      intro y hy
      have hh := (mem_rootSet_of_ne (cyclotomic.monic 10 ℚ).ne_zero).mp hy
      change eval₂ (algebraMap ℚ Ω) y (cyclotomic 10 ℚ) = 0 at hh
      rw [eval₂_eq_eval_map,map_cyclotomic] at hh
      apply mem_root
      simp only [testPolynomial,eval_mul,hh,zero_mul]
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
      have hh : ∏ i, ((a j)^(e i) - (p i : Ω)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ha,sub_self])
      change (testPolynomial Ω p e).eval (a j) = 0
      simp only [testPolynomial, eval_mul, eval_prod, eval_sub, eval_pow, eval_X, eval_C, hh, mul_zero]
  · have hs := spl.map (algebraMap L Ω)
    rw [Polynomial.map_map] at hs
    have eq : (algebraMap L Ω).comp (algebraMap ℚ L) = algebraMap ℚ Ω := Subsingleton.elim _ _
    rw [eq] at hs
    exact (IntermediateField.splits_iff_mem (F := L.restrictScalars ℚ) hs).mp
      (by rw [hmap]; exact spl)

end RokickiConstant.TenthNonresidue
