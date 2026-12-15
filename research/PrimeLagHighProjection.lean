/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighNormalize
import research.PrimeLagHighWindow
import research.PrimeLagBandProjection

/-! # The same clipped test retains a positive prime projection -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius
variable {r : ℕ}

private theorem imaginary (r n H : ℕ) :
    2 * windowProduct (oddPrime (2*n)) H (shellPrimes n) (sample r n) -
      windowProduct (oddPrime (2*n)) H (sample r n) (sample r n) ≤
      projection n H (windowTest n H (level r n) 20) := by
  rw [sample_window]
  unfold windowProduct projection
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [(prime_test_pair n H x).1,(prime_test_pair n H x).2]
  nlinarith only [sq_nonneg (testWindow (oddPrime (2*n)) H turnRe (sample r n) x)]


theorem retains_of_anchor (hr : 2 ≤ r) (h : rate r 1) :
    ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H → (H:ℝ) ≤ (Real.log n)^A →
      share r / 16 * H * n ≤ projection n H (windowTest n H (level r n) 20) := by
  intro A
  have hδ : 0 < share r / 32 := div_pos (share_pos hr) (by norm_num)
  filter_upwards [diagonal_lower hr,tapered_bound hr hδ (mixedRate hr h) A,
    tapered_bound hr hδ (squareRate hr) A] with n hd hm hs H hH hh
  refine le_trans ?_ (imaginary r n H)
  rw [raceProjectionLaw_proof,raceProjectionLaw_proof,mul_left_comm (2:ℝ),← mul_sub,
    mul_comm (share r / 16) (H:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [hd,(abs_le.mp (hm H hH hh)).1,(abs_le.mp (hs H hH hh)).2])
    (Nat.cast_nonneg _)

theorem projectionLaw_of_progressions (hr : 2 ≤ r) (hb : lagProgressions) : projectionLaw r :=
  ⟨share r / 16,div_pos (share_pos hr) (by norm_num),
    retains_of_anchor hr (rate_of_progressions hr hb (by omega))⟩

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.projectionLaw_of_progressions
