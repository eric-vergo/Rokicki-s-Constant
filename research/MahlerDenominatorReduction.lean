/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerMonomial
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Finite kernel rank after clearing a Mahler denominator
-/

open PowerSeries
open scoped Polynomial

namespace RokickiConstant

variable {K : Type} [Field K]

/-- Clearing the unit part of the leading polynomial leaves only a monomial on the
left. A polynomial multiple of its solution has finite kernel rank. -/
theorem fg_radixKernel_of_clearing_polynomial {b : ℕ} (hb : 2 ≤ b)
    {F : PowerSeries K} (a d : ℕ) (P : Fin d → K[X]) (D H : K[X])
    (hD : D.coeff 0 ≠ 0) (hH : H.coeff 0 ≠ 0)
    (hc : ∀ j : ℕ, D * H ∣ Polynomial.expand K (b ^ (j + 1)) H)
    (h : X ^ a * (D : PowerSeries K) * F = ∑ i, (P i : PowerSeries K) *
      expand (b ^ (i.val + 1)) (pow_ne_zero _ (by omega)) F) :
    (Submodule.span K (radixKernel b fun n ↦ coeff n F)).FG := by
  classical
  have unitH : IsUnit (H : PowerSeries K) := isUnit_iff_constantCoeff.mpr
    (by simpa [Polynomial.constantCoeff_coe] using (isUnit_iff_ne_zero.mpr hH))
  obtain ⟨E, hE⟩ := (show (H : PowerSeries K) ∣ F from unitH.dvd)
  choose C hC using hc
  let B (i : Fin d) := b ^ (i.val + 1)
  have hterm (i : Fin d) : (P i : PowerSeries K) * expand (B i) (by dsimp [B]; positivity) F =
      ((D : PowerSeries K) * H) *
        (((P i * C i.val : K[X]) : PowerSeries K) * expand (B i) (by dsimp [B]; positivity) E) := by
    rw [hE, map_mul, ← coe_polynomial_expand, hC i.val]
    simp only [Polynomial.coe_mul]
    ring
  have hnew : X ^ a * E = (0 : PowerSeries K) + ∑ i,
      ((P i * C i.val : K[X]) : PowerSeries K) *
        expand (B i) (by dsimp [B]; positivity) E := by
    change X ^ a * (D : PowerSeries K) * F = ∑ i, (P i : PowerSeries K) *
      expand (B i) _ F at h
    simp_rw [hterm] at h
    rw [← Finset.mul_sum, hE] at h
    have hDH : (D : PowerSeries K) * H ≠ 0 := mul_ne_zero
      (fun hz ↦ hD (by simpa using congrArg (coeff 0) hz))
      (fun hz ↦ hH (by simpa using congrArg (coeff 0) hz))
    simp only [zero_add]
    apply mul_left_cancel₀ hDH
    convert h using 1; ring
  rw [hE]
  exact fg_radixKernel_of_monomial hb a d 0 (fun i ↦ P i * C i.val) H (by simpa using hnew)

end RokickiConstant
