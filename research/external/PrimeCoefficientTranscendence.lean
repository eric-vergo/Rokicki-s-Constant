/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCoefficientSeries
import research.external.CharacteristicZero

/-! # Transcendence of the odd-prime coefficient series -/

open PowerSeries
open scoped Polynomial RatFunc LaurentSeries

namespace RokickiConstant.PrimeCoefficient

/-- The normalized digit reduction is transcendental over the binary rational function field. -/
theorem transcendental_normalized_mod_two :
    Transcendental (RatFunc (ZMod 2)) ((normalized (ZMod 2)) : (ZMod 2)⸨X⸩) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [normalized_two]
  exact External.transcendental_series_of_zero_runs_of_mean 2 Real.rokickiDigit
    Real.rokickiDigit_le_one External.rokickiDigit_mean_and_zero_runs.2
    (by norm_num) External.rokickiDigit_mean_and_zero_runs.1

private theorem map_normalized (R : Type*) [CommRing R] :
    map (Int.castRingHom R) (normalized ℤ) = normalized R := by
  ext n
  simp only [normalized, coeff_map, coeff_mk, map_natCast]

/-- The normalized series is transcendental over every characteristic-zero rational
function field. -/
theorem transcendental_normalized (K : Type*) [Field K] [CharZero K] :
    Transcendental (RatFunc K) ((normalized K) : K⸨X⸩) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := transcendental_ratFunc_of_zmod 2 K (normalized ℤ) (by
    rw [map_normalized]
    exact transcendental_normalized_mod_two)
  simpa only [map_normalized] using h

private theorem geometric_isAlgebraic (K : Type*) [Field K] :
    IsAlgebraic (RatFunc K) ((mk (1 : ℕ → K) : K⟦X⟧) : K⸨X⸩) := by
  let g : K⸨X⸩ := ((mk (1 : ℕ → K) : K⟦X⟧) : K⸨X⸩)
  let u : RatFunc K := 1 - RatFunc.X
  have hu : algebraMap (RatFunc K) K⸨X⸩ u = ((1 - X : K⟦X⟧) : K⸨X⸩) := by
    change ((u : RatFunc K) : K⸨X⸩) = _
    simp [u, PowerSeries.coe_sub]
  have hmul : algebraMap (RatFunc K) K⸨X⸩ u * g = 1 := by
    rw [hu, mul_comm]
    simpa only [g, PowerSeries.coe_mul, PowerSeries.coe_one] using
      congrArg (fun s : K⟦X⟧ ↦ (s : K⸨X⸩)) (mk_one_mul_one_sub_eq_one K)
  exact (isAlgebraic_algebraMap u).of_mul
    (mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul_eq_one hmul))
    (hmul ▸ isAlgebraic_one)

/-- The literal series with coefficients 3, 5, 7, … is transcendental over every
characteristic-zero rational function field. -/
theorem transcendental_series (K : Type*) [Field K] [CharZero K] :
    Transcendental (RatFunc K) ((series K) : K⸨X⸩) := by
  intro h
  apply transcendental_normalized K
  have he : ((series K : K⟦X⟧) : K⸨X⸩) -
      ((mk (1 : ℕ → K) : K⟦X⟧) : K⸨X⸩) =
      2 * ((normalized K : K⟦X⟧) : K⸨X⸩) := by
    change algebraMap K⟦X⟧ K⸨X⸩ (series K) - algebraMap K⟦X⟧ K⸨X⸩ (mk 1) =
      2 * algebraMap K⟦X⟧ K⸨X⸩ (normalized K)
    rw [series_eq, map_add, map_mul, map_ofNat]
    exact add_sub_cancel_right _ _
  have htwo : IsAlgebraic (RatFunc K) (2 : K⸨X⸩) := by
    simpa only [map_ofNat] using isAlgebraic_algebraMap (A := K⸨X⸩) (2 : RatFunc K)
  have hne : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C : K →+* K⸨X⸩)]
    exact (map_ne_zero (HahnSeries.C : K →+* K⸨X⸩)).mpr (by norm_num)
  exact htwo.of_mul (mem_nonZeroDivisors_of_ne_zero hne)
    (he ▸ h.sub (geometric_isAlgebraic K))

end RokickiConstant.PrimeCoefficient

#print axioms RokickiConstant.PrimeCoefficient.transcendental_normalized_mod_two
#print axioms RokickiConstant.PrimeCoefficient.transcendental_normalized
#print axioms RokickiConstant.PrimeCoefficient.transcendental_series
