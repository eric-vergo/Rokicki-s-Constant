/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCoefficientDilates
import research.external.Shiu

/-! # The full unbounded odd-prime series has no linear Mahler equation -/

open PowerSeries
open scoped LaurentSeries RatFunc
namespace RokickiConstant.External

/-- One and every iterated dilation of the full odd-prime series are linearly independent
over the rational function field, in every integer radix at least two. -/
theorem independent_primeCoefficient_dilates (K : Type*) [Field K] [CharZero K]
    {b : ℕ} (hb : 2 ≤ b) : LinearIndependent (RatFunc K) (fun i : Option ℕ ↦
      ((i.elim 1 (fun j ↦ expand (b ^ j) (pow_ne_zero _ (by omega)) (PrimeCoefficient.series K)) :
        PowerSeries K) : LaurentSeries K)) := by
  obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  let : Fact p.Prime := ⟨hp⟩
  exact PrimeCoefficient.independent_series hb hpb (shiuHypothesis (by have := hp.pos; omega)) K

end RokickiConstant.External

#print axioms RokickiConstant.External.independent_primeCoefficient_dilates
