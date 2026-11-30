/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCoefficientFrobenius
import research.IntegerSeriesBoundaryTargets
import research.external.Shiu

/-! # Characteristic-by-characteristic classification of the full odd-prime series -/

open PowerSeries
open scoped RatFunc LaurentSeries
namespace RokickiConstant.PrimeCoefficient

/-- The normalized series reduces to a transcendental series at every prime. -/
theorem transcendental_normalized_at_prime (p : ℕ) [hp : Fact p.Prime] :
    Transcendental (RatFunc (ZMod p)) ((normalized (ZMod p) : PowerSeries (ZMod p)) :
      LaurentSeries (ZMod p)) :=
  transcendental_normalized_mod (External.shiuHypothesis (by have := hp.out.pos; omega))

/-- At every odd prime the raw prime coefficients give a transcendental series. -/
theorem transcendental_series_at_odd_prime (p : ℕ) [hp : Fact p.Prime] (hodd : 2 < p) :
    Transcendental (RatFunc (ZMod p)) ((series (ZMod p) : PowerSeries (ZMod p)) :
      LaurentSeries (ZMod p)) :=
  transcendental_series_mod_odd hodd (External.shiuHypothesis (by have := hp.out.pos; omega))

private theorem map_series (T : Type*) [Field T] :
    map (Int.castRingHom T) (series ℤ) = series T := by
    ext n
    simp only [series, coeff_map, coeff_mk, map_natCast]

/-- Using the prime three gives characteristic-zero transcendence directly from Frobenius. -/
theorem transcendental_series_of_frobenius (K : Type*) [Field K] [CharZero K] :
    Transcendental (RatFunc K) ((series K : PowerSeries K) : LaurentSeries K) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := transcendental_ratFunc_of_zmod 3 K (series ℤ) (by
    rw [map_series]
    exact transcendental_series_at_odd_prime 3 (by decide))
  simpa only [map_series] using h

/-- The only input remaining for the full natural boundary on this pin is Pólya–Carlson. -/
theorem naturalBoundary_of_polyaCarlson (h : IntegerPolyaCarlson) :
    HasNaturalBoundary (fun z ↦ ∑' n, (oddPrime n : ℂ) * z ^ n) :=
  naturalBoundary_of_integerPolyaCarlson h (transcendental_series_of_frobenius ℂ)

end RokickiConstant.PrimeCoefficient

#print axioms RokickiConstant.PrimeCoefficient.transcendental_normalized_at_prime
#print axioms RokickiConstant.PrimeCoefficient.transcendental_series_at_odd_prime
#print axioms RokickiConstant.PrimeCoefficient.transcendental_series_of_frobenius
#print axioms RokickiConstant.PrimeCoefficient.naturalBoundary_of_polyaCarlson
