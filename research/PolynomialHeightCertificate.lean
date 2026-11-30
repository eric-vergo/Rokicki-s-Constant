/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PolynomialHeightTargets

/-! # Exact row certificates for polynomial height exclusions -/

open Finset Matrix

namespace RokickiConstant.Height

/-- A small real error forces the integer row pairing with a putative relation to vanish. -/
theorem rowCertificateLaw_proof : rowCertificateLaw := by
  intro x d H A hdet herr a ha hmax hroot
  apply ha (Matrix.eq_zero_of_mulVec_eq_zero hdet ?_)
  funext i
  let z : ℤ := ∑ j, A i j * a j
  have hz : -(z : ℝ) = ∑ j, ((A i 0 : ℝ) * x^j.val - A i j) * a j := by
    simp only [sub_mul, sum_sub_distrib]
    have h0 : (∑ j, (A i 0 : ℝ) * x ^ j.val * a j) = 0 := by
      rw [← mul_zero (A i 0 : ℝ), ← hroot, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    simp only [h0,zero_sub]
    dsimp only [z]
    push_cast
    rfl
  have hnorm : |(z : ℝ)| < 1 := calc
    _ = |∑ j, ((A i 0 : ℝ)*x^j.val - A i j) * a j| := by rw [← hz,abs_neg]
    _ ≤ ∑ j, |((A i 0 : ℝ)*x^j.val - A i j) * a j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (H : ℝ) * |(A i 0 : ℝ)*x^j.val - A i j| := by
      apply sum_le_sum
      intro j _
      rw [abs_mul,mul_comm (H : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact_mod_cast (show |a j| ≤ (H : ℤ) by simpa using (Int.ofNat_le.mpr (hmax j)))
    _ < 1 := by rw [← mul_sum]; exact herr i
  have hzi : |z| < (1 : ℤ) := by exact_mod_cast hnorm
  change z = 0
  obtain ⟨hl, hr⟩ := abs_lt.mp hzi
  omega

#print axioms rowCertificateLaw_proof

end RokickiConstant.Height
