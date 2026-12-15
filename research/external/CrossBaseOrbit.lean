/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOrbitFactor
import research.CrossBaseOrbitExample
import research.external.CrossBaseRelations

/-! # Signed rotation test for rational offsets of the two prime values -/

namespace RokickiConstant.External

open CrossBase

/-- On any reduced odd denominator, a factor fixed by the rotation
leaves a nonzero signed orbit unless the whole denominator is fixed. -/
theorem three_mul_add_sub_digitSeries_fourth_factor_orbit : factorOrbitRestriction := by
  intro Q q R n t A ho hc he hr h
  let r : ℚ := A / (2 ^ t * Q)
  have hr' : (r : ℝ) = A / (2 ^ t * Q) := by simp [r]
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re] at h
  obtain ⟨w, a, hw, ha, hy⟩ := Orbit.primitive Real.rokickiDigit_le_one
    ((consecutivePrimesRuns_four (.inl rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_zero_iff)
    ((consecutivePrimesRuns_four (.inr rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_one_iff) ho hc hr' (by
        simpa only [hr', binaryTail_zero, expansionTail_zero, Real.rokickiConstant,
          Real.rokickiConstantBase] using h)
  exact Orbit.factor hw ha hy ho.pos he hr

/-- The arithmetic endpoint 2895 is excluded by rotating at the
period of its divisor fifteen. -/
theorem three_mul_add_sub_digitSeries_fourth_ne_reduced_2895 (t : ℕ) (A : ℤ)
    (hc : Nat.Coprime 2895 A.natAbs) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 2895) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 2895) := by
  have h := three_mul_add_sub_digitSeries_fourth_factor_orbit
    2895 193 15 2 t A (by decide) hc (by decide) (by decide)
  push_cast at h
  rw [← not_or]
  exact fun he ↦ not_signedOrbit_193 ((h he).resolve_left (by decide))

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_factor_orbit
#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_ne_reduced_2895
