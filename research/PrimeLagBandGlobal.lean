/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandWeight
import research.PrimeLagBandExpansion

/-! # Global expansion for four unit slots on the same prime anchor -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem jointExpansionLaw_proof : jointExpansionLaw := by
  obtain ⟨K,hK,hb⟩ := bandExpansionLaw_proof 4 (by norm_num)
  obtain ⟨C,hC,hw⟩ := total_weight hK
  refine ⟨C,(K+1)^2,hC,by positivity,fun y hy m σ hσ ↦ ?_⟩
  have hm : m ≤ 4 := by simpa using Fintype.card_le_of_surjective σ hσ
  choose c hf hu hg using fun j : Fin (y+1) ↦ hb (primes y j.val)
    (fun _ hp ↦ all_prime _ (primes_sub _ _ hp))
    (bandHarmonicLaw_proof _ _) (20+j.val) m σ hσ
  let f (e : ↥(allPrimes y) → Label m) := ∏ j : Fin (y+1), c j (restrictBand e j)
  refine ⟨f,fun a ↦ ?_,fun e ↦ ?_⟩
  · rw [jointMean,← Fin.prod_univ_eq_prod_range]
    simp_rw [hf]
    rw [Fintype.prod_sum]
    symm
    refine Fintype.sum_bijective _ (restrict_bijective y m) _ _ fun e ↦ ?_
    rw [prod_mul_distrib]
    exact congrArg (f e * ·) (restrict_prod e (fun p l ↦ hit p a l)).symm
  · unfold f
    rw [Finset.abs_prod]
    refine le_trans (Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _)
      (fun j _ ↦ uniform_cost hK y j.val hm (c j) (hu j) (hg j) (restrictBand e j))) ?_
    rw [prod_mul_distrib,restrict_prod e (cost ((K+1)^2)),cost_eq]
    exact mul_le_mul_of_nonneg_right (hw y hy m)
      (prod_nonneg fun _ _ ↦ cost_nonneg (sq_nonneg _) _ _)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.jointExpansionLaw_proof
