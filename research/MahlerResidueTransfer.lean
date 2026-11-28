/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ReductionModP

/-! # Transfer of independence from a finite residue field to an ambient field -/

open PowerSeries
open scoped Polynomial RatFunc LaurentSeries

namespace RokickiConstant

variable {A : Type*} [CommRing A] {k : Type*} [Field k] [Finite k]
  {K : Type*} [Field K] (red : A →+* k) (hred : Function.Surjective red)
  (inc : A →+* K) (hinc : Function.Injective inc)

include hred hinc

/-- Independence of a family of coefficient streams over a finite residue field lifts
through an injective map of the coefficient ring into any field. -/
theorem linearIndependent_map_residue {ι : Type*} (v : ι → PowerSeries A)
    (h : LinearIndependent k fun i ↦ map red (v i)) :
    LinearIndependent K fun i ↦ map inc (v i) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have := Fintype.ofFinite k
  let g (i : s) := v i.val
  have hi : LinearIndependent k fun i : s ↦ map red (g i) := h.comp _ Subtype.val_injective
  have hrow : ∀ c : s → k, c ≠ 0 → ∃ n, ∑ i, c i * red (coeff n (g i)) ≠ 0 := by
    intro c hc
    by_contra! H
    refine hc (funext <| Fintype.linearIndependent_iff.mp hi c ?_)
    ext n
    simpa [coeff_map, map_sum] using H n
  choose! row hrow using hrow
  let N := (Finset.univ : Finset (s → k)).sup row + 1
  let M : Matrix (Fin N) s A := Matrix.of fun n i ↦ coeff n.val (g i)
  have hinj : LinearMap.ker (Matrix.toLin' (M.map red)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    by_contra hn
    have hlt : row c < N := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ c))
    apply hrow c hn
    simpa [M, Matrix.mulVec, dotProduct, Matrix.map_apply, mul_comm] using congrFun hc ⟨row c, hlt⟩
  obtain ⟨t, ht⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  choose lift hlift using hred
  let B : Matrix s (Fin N) A := Matrix.of fun i n ↦ lift (LinearMap.toMatrix' t i n)
  have hB : B.map red = LinearMap.toMatrix' t := by ext; simp [B, Matrix.map_apply, hlift]
  have hBM : (B * M).map red = 1 := by
    rw [Matrix.map_mul, hB, ← LinearMap.toMatrix'_toLin' (M.map red), ← LinearMap.toMatrix'_comp,
      ht, LinearMap.toMatrix'_id]
  have hdet : (B * M).det ≠ 0 := by
    intro hz
    have hh := congrArg red hz
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hBM, Matrix.det_one, map_zero] at hh
    exact one_ne_zero hh
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm : (M.map inc).mulVec c = 0 := by
    ext n
    simpa [M, g, Matrix.mulVec, dotProduct, Matrix.map_apply, coeff_map, map_sum, mul_comm] using
      congrArg (coeff n.val) hc
  have hbm : ((B * M).map inc).mulVec c = 0 := by
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hm, Matrix.mulVec_zero]
  have hdetK : ((B * M).map inc).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff inc hinc).mpr hdet
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetK hbm)

/-- The same transfer over rational function fields, for integral formal series embedded
in Laurent series. -/
theorem linearIndependent_ratFunc_map_residue {ι : Type*} (v : ι → PowerSeries A)
    (h : LinearIndependent (RatFunc k) fun i ↦ ((map red (v i) : PowerSeries k) : LaurentSeries k)) :
    LinearIndependent (RatFunc K) fun i ↦ ((map inc (v i) : PowerSeries K) : LaurentSeries K) := by
  apply linearIndependent_ratFunc_iff.mpr
  apply linearIndependent_of_X_pow_mul
  have hi := linearIndependent_X_pow_mul (linearIndependent_ratFunc_iff.mp h)
  have hh := linearIndependent_map_residue red hred inc hinc
    (fun i : ℕ × ι ↦ X ^ i.1 * v i.2) (by simpa using hi)
  simpa using hh

end RokickiConstant
