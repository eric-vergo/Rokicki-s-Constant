/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBias
import research.PolynomialHeightCertificate
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-! # A kernel-checked quadratic exclusion from the first 24 actual prime digits -/

open Real Matrix Finset

namespace RokickiConstant.Height

/-- The 24 prime digits suffice to rule out every nonzero integer polynomial of degree
at most two and coefficient height at most 110. -/
theorem excludesHeight_rokickiConstant_two : ExcludesHeight rokickiConstant 2 110 := by
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    !![12500, 8755, 6132; 26749, 18735, 13122; 42480, 29753, 20839]
  apply rowCertificateLaw_proof rokickiConstant 2 110 A
  · change A.det ≠ 0
    rw [Matrix.det_fin_three]
    dsimp only [A]
    decide +kernel
  have h := CrossBase.primePrefix_bounds
  let x := rokickiConstant
  have lo : (11750764 : ℝ) / 16777216 ≤ x := by dsimp [x]; linarith [h.1]
  have hi : x ≤ (11750765 : ℝ) / 16777216 := by dsimp [x]; linarith [h.2.1]
  have hx : 0 ≤ x := by linarith
  have lo₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11750764/16777216) lo 2
  have hi₂ := pow_le_pow_left₀ hx hi 2
  intro i
  change (110 : ℝ) * ∑ j : Fin 3, |(A i 0 : ℝ) * x^j.val - A i j| < 1
  norm_num at lo₂ hi₂
  fin_cases i <;> norm_num [A, Fin.sum_univ_succ, abs] <;>
    simp only [max_def] <;> split_ifs <;> linarith

#print axioms excludesHeight_rokickiConstant_two

end RokickiConstant.Height
