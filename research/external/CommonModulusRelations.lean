/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.Shiu
import research.CommonModulusFourFive
import research.CommonModulusQuadratic

/-! # Rational relations across native prime moduli -/

namespace RokickiConstant.External

/-- Native readings have a rational linear combination exactly when their corrected
pullback weight is constant on a common multiple of all moduli. -/
theorem exists_sum_nativePrimeReadings_eq_ratCast_iff {ι : Type*} [Fintype ι]
    {q : ι → ℕ} [∀ i, NeZero (q i)] {Q b : ℕ} [NeZero Q]
    (hq : ∀ i, q i ∣ Q) (hb : 2 ≤ b) (c : ι → ℚ) (w : ∀ i, (ZMod (q i))ˣ → ℚ) :
    (∃ r : ℚ, (∑ i, (c i : ℝ) * Real.weightedResidueConstant (q i) b (w i)) = (r : ℝ)) ↔
      ∀ u v, commonPrimeWeight hq b c w u = commonPrimeWeight hq b c w v :=
  (shiuHypothesis (NeZero.pos Q)).exists_sum_nativePrimeReadings_eq_ratCast_iff hq hb c w

/-- One and the native signed prime readings of any finite family of pairwise distinct
primitive nonprincipal rational characters are independent. -/
theorem nativeQuadraticRank {ι : Type*} [Finite ι] {q : ι → ℕ} [∀ i, NeZero (q i)]
    {χ : ∀ i, DirichletCharacter ℚ (q i)} {b : ℕ} (hb : 2 ≤ b)
    (hprim : ∀ i, (χ i).IsPrimitive) (hne : ∀ i, χ i ≠ 1)
    (hinj : Function.Injective (fun i ↦ (⟨q i, χ i⟩ : Σ p : ℕ, DirichletCharacter ℚ p))) :
    NativeQuadraticRank q χ b := by
  let : Fintype ι := Fintype.ofFinite ι
  let Q := ∏ i, q i
  let : NeZero Q := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ ↦ NeZero.ne (q i))⟩
  exact (shiuHypothesis (NeZero.pos Q)).commonModulusQuadratic hb
    (fun i ↦ Finset.dvd_prod_of_mem q (Finset.mem_univ i)) hprim hne hinj

/-- The original constant and the native reading of nonsquare residues modulo five are
independent over the rationals together with one. -/
theorem linearIndependent_rokickiConstant_fiveNonsquare :
    LinearIndependent ℚ ![(1 : ℝ), Real.rokickiConstant, fiveNonsquareReading] :=
  (shiuHypothesis (by decide : 0 < 20)).linearIndependent_rokickiConstant_fiveNonsquare

end RokickiConstant.External

#print axioms RokickiConstant.External.exists_sum_nativePrimeReadings_eq_ratCast_iff
#print axioms RokickiConstant.External.nativeQuadraticRank
#print axioms RokickiConstant.commonModulusTransfer
#print axioms RokickiConstant.External.linearIndependent_rokickiConstant_fiveNonsquare
#print axioms RokickiConstant.fourFive_commonOffsets
