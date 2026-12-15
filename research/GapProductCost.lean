/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapSampleCost

/-! # Joint information bound from a shared sample, without independence -/

open Finset Real
namespace RokickiConstant.GapCarry

theorem productCostLaw_proof : productCostLaw := by
  intro α β _ _ m I J Y X g hm hi hg
  let Z (i : ℕ) (r : Fin m) := X (g r i)
  let q (z : Fin m → β) := ∏ r, observedMass J X (z r)
  have hp (i) (h : i ∈ I) (r : Fin m) : 0 < observedMass J X (Z i r) :=
    observedMass_pos (mem_image_of_mem X (hm r h))
  have hq (z) (hz : z ∈ I.image Z) : 0 < q z := by
    obtain ⟨i,he,rfl⟩ := mem_image.mp hz
    exact prod_pos fun r _ ↦ hp i he r
  have hs : ∑ z ∈ I.image Z, q z ≤ 1 := by
    have hu : I.image Z ⊆ Fintype.piFinset (fun _ : Fin m ↦ J.image X) := by
      intro z hz
      obtain ⟨i,he,rfl⟩ := mem_image.mp hz
      exact Fintype.mem_piFinset.mpr fun r ↦ mem_image_of_mem X (hm r he)
    refine (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ ↦
      prod_nonneg fun _ _ ↦ observedMass_nonneg _ _ _)).trans ?_
    rw [← Finset.sum_pow' _ (observedMass J X)]
    exact pow_le_one₀ (sum_nonneg fun _ _ ↦ observedMass_nonneg _ _ _) (observedMass_sum J X)
  refine (sampleCost_cross Y Z q (fun i hi j hj h ↦ hg i hi j hj (congrFun h)) hq hs).trans ?_
  have he (i) (h : i ∈ I) : -log (q (Z i)) =
      ∑ r : Fin m, -log (observedMass J X (X (g r i))) := by
    rw [log_prod (fun r _ ↦ (hp i h r).ne'),sum_neg_distrib]
  rw [sum_congr rfl he,sum_comm]
  have ht (r : Fin m) (_ : r ∈ univ) :
      ∑ i ∈ I, -log (observedMass J X (X (g r i))) ≤ sampleCost J X := by
    rw [sampleCost_eq]
    have hu : I.image (g r) ⊆ J := image_subset_iff.mpr (fun _ hj ↦ hm r hj)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu fun _ hj _ ↦ antiLog_nonneg hj)
    rw [sum_image (hi r)]
  exact (sum_le_sum ht).trans_eq (by simp)

end RokickiConstant.GapCarry
