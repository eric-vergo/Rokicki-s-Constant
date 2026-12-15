/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSlots
import research.PrimeLagHighTargets

/-! # Transposing the slot expansion over independent prime coordinates -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High
variable {k : ℕ}

theorem transpose_test (B : Finset ℕ) (L : ℕ) (v : Fin k → ℕ) :
    ∏ i, truncated B L (v i) =
      ∑ t ∈ retained k B L, ∏ p : ↥B, ∏ i ∈ t p, localTerm p.val (v i) := by
  simp_rw [truncated_subtype]
  rw [Fintype.prod_sum]
  simp_rw [prod_ite_zero]
  rw [retained,sum_filter]
  refine sum_bij' (fun s _ ↦ transpose s) (fun t _ ↦ transpose t)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ transpose_twice _) (fun _ _ ↦ transpose_twice _) ?_
  intro s _
  have h (i : Fin k) : #{p | i ∈ transpose s p} = (s i).card := by
    change (transpose (transpose s) i).card = _
    rw [transpose_twice]
  simp only [h,mem_univ,forall_const]
  congr 1
  simp only [transpose,prod_filter]
  rw [prod_comm]
  simp only [← prod_filter,filter_mem_eq_inter,univ_inter]

theorem bandSlotsLaw_proof : bandSlotsLaw k := by
  intro B hb L m σ a
  let A := residues true (period B)
  let f (t : ↥B → Slots k) (p : ↥B) (j : ℕ) := ∏ i ∈ t p, localTerm p.val (j + a (σ i))
  have hc : (A.card:ℝ) = ∏ p : ↥B, (p.val-1:ℝ) := by
    rw [show A.card = _ from residue_count hb true,Nat.cast_prod]
    refine prod_congr rfl fun p _ ↦ ?_
    simp [classes,Nat.card_Ico,Nat.cast_sub (hb _ p.property).one_le]
  have hu (u : ℕ) :
      ∏ i, truncated B L (u + a (σ i)) = ∑ t ∈ retained k B L, ∏ p, f t p (u % p.val) := by
    rw [transpose_test B L (fun i ↦ u + a (σ i))]
    exact sum_congr rfl fun _ _ ↦ prod_congr rfl fun p _ ↦ prod_congr rfl fun _ _ ↦
      periodic_term _ _ _
  change (∑ u ∈ A, ∏ i, truncated B L (u + a (σ i))) / (A.card:ℝ) = _
  simp_rw [hu]
  rw [sum_comm,Finset.sum_div,hc]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [show ∑ u ∈ A, ∏ p, f t p (u % p.val) = _ from crt_sum hb true (f t),
    ← prod_div_distrib]
  rfl

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.bandSlotsLaw_proof
