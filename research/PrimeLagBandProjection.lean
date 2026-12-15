/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandNormalize
import research.PrimeLagBandParameterTargets
import research.PrimeLagProjection

/-! # The signed projection retains a positive fraction of the main term -/

open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem imaginary (n H : ℕ) :
    2 * windowProduct (oddPrime (2*n)) H (shellPrimes n) (scaled n) -
      windowProduct (oddPrime (2*n)) H (scaled n) (scaled n) ≤
      projection n H (windowTest n H (depth n) 20) := by
  rw [scaled_window]
  unfold windowProduct projection
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [(prime_test_pair n H x).1,(prime_test_pair n H x).2]
  nlinarith only [sq_nonneg (testWindow (oddPrime (2*n)) H turnRe (scaled n) x)]

theorem retains_of_anchor (hr : anchorRate 1) : retains (1/10000) := by
  intro A
  filter_upwards [diagonal_lower,tapered_bound (mixedRate hr) A,tapered_bound squareRate A]
    with n hd hm hs H hH hh
  refine le_trans ?_ (imaginary n H)
  rw [raceProjectionLaw_proof,raceProjectionLaw_proof,mul_left_comm (2:ℝ),← mul_sub,
    mul_comm ((1:ℝ)/10000) (H:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [hd,(abs_le.mp (hm H hH hh)).1,(abs_le.mp (hs H hH hh)).2,
      Nat.cast_nonneg (α := ℝ) n]) (Nat.cast_nonneg _)

theorem projection_of_anchor (hr : anchorRate 1) : projectionLaw :=
  ⟨1/10000,by norm_num,retains_of_anchor hr⟩

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.projection_of_anchor
