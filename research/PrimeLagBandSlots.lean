/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandTranspose
import research.PrimeLagBandCRT

/-! # A product of local slot means over independent unit residues -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem periodic_term (p u a : ℕ) : localTerm p (u + a) = localTerm p (u % p + a) := by
  simp only [localTerm,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_mod]

theorem bandSlotsLaw_proof : bandSlotsLaw := by
  intro B hb L m σ a
  let A := residues true (period B)
  let f (t : ↥B → Slots) (p : ↥B) (j : ℕ) := ∏ i ∈ t p, localTerm p.val (j + a (σ i))
  have hc : (A.card:ℝ) = ∏ p : ↥B, (p.val-1:ℝ) := by
    rw [show A.card = _ from residue_count hb true,Nat.cast_prod]
    refine prod_congr rfl fun p _ ↦ ?_
    simp [classes,Nat.card_Ico,Nat.cast_sub (hb _ p.property).one_le]
  have hu (u : ℕ) :
      ∏ i, truncated B L (u + a (σ i)) = ∑ t ∈ retained B L, ∏ p, f t p (u % p.val) := by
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

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.bandSlotsLaw_proof
