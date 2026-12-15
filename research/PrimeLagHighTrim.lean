/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagLinearTargets

/-! # A bounded test needs only a first moment of the charge -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

private theorem abs_trim {u : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    |trim u x| ≤ u ∧ |trim u x| ≤ |x| := by
  unfold trim
  rw [abs_le,abs_le]
  refine ⟨⟨le_max_left _ _,max_le (neg_nonpos.mpr hu |>.trans hu) (min_le_left _ _)⟩,?_,?_⟩
  · exact (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hu) (neg_abs_le _)).trans
      (le_max_right _ _)
  exact max_le ((neg_nonpos.mpr hu).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))

theorem trimTransferLaw_proof : trimTransferLaw := by
  intro n H d T κ K hk hh hb hp ht
  let U (x : ℕ) := trim (K*d) (T x)
  let s := range (oddPrime (2*n) + H)
  have h₁ : projection n H T ≤ projection n H U + 2 * residual n H T (K*d) := by
    rw [projection,projection,residual,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_trim (by positivity : 0 ≤ K*d) (T x)).2 2
    rw [sq_abs,sq_abs] at h
    unfold U
    linarith only [h]
  have h₂ : ∑ x ∈ s, charge n H d x * |U x| ≤ H * (lagMatches n d : ℝ) * (K*d) := by
    rw [← charge_sum,sum_mul]
    exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (abs_trim (by positivity) _).1
      (by unfold charge; positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ))
  unfold s at h₂
  linarith only [h₁,h₂,four_bound n H d U,hb,hp,ht]

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.trimTransferLaw_proof
