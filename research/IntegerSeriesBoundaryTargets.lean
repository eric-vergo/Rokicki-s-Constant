/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.AnalyticContinuation
import RokickiConstant.General.ReductionModP
import research.PrimeCoefficientRadius

/-! # The unrestricted integer-coefficient Pólya–Carlson input -/

open PowerSeries
open scoped LaurentSeries RatFunc
namespace RokickiConstant.PrimeCoefficient

/-- Radius-one integer series are rational or have the unit circle as a natural boundary.
Convergence in every smaller disk and failure somewhere in each larger disk express
exact radius one without putting any restriction on convergence at boundary points. -/
def IntegerPolyaCarlson : Prop := ∀ a : ℕ → ℤ,
  (∀ z : ℂ, ‖z‖ < 1 → Summable (fun n ↦ (a n : ℂ) * z ^ n)) →
  (∀ R : ℝ, 1 < R → ∃ z : ℂ, ‖z‖ < R ∧ ¬ Summable (fun n ↦ (a n : ℂ) * z ^ n)) →
  (∃ r : RatFunc ℂ, algebraMap (RatFunc ℂ) (LaurentSeries ℂ) r =
    ((mk (fun n ↦ (a n : ℂ)) : PowerSeries ℂ) : LaurentSeries ℂ)) ∨
    HasNaturalBoundary (fun z ↦ ∑' n, (a n : ℂ) * z ^ n)

/-- The full odd-prime series satisfies the analytic conclusion of Pólya–Carlson. -/
theorem naturalBoundary_of_integerPolyaCarlson (hpc : IntegerPolyaCarlson)
    (ht : Transcendental (RatFunc ℂ) ((series ℂ : PowerSeries ℂ) : LaurentSeries ℂ)) :
    HasNaturalBoundary (fun z ↦ ∑' n, (oddPrime n : ℂ) * z ^ n) := by
  have h := hpc (fun n ↦ (oddPrime n : ℤ))
  simp only [Int.cast_natCast] at h
  apply (h (fun z hz ↦ (summable_iff z).mpr hz) (fun R hR ↦ ⟨1, by simpa using hR,
    fun hh ↦ by simpa using (summable_iff 1).mp hh⟩)).resolve_left
  rintro ⟨r,hr⟩
  exact ht (hr ▸ isAlgebraic_algebraMap r)

end RokickiConstant.PrimeCoefficient
