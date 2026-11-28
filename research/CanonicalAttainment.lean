/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CanonicalAttainmentTargets
import research.SpectrumTransferMultiplicity

/-! # Attainment on an individual canonical modulus -/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.PNT.ModulusTargets

/-- A finite necessary and sufficient test for attainment at a specified level. -/
theorem canonicalAttained_iff (N : ℕ) (v : ℝ) :
    canonicalAttained N v ↔ ∃ j ≤ #(resolvedClasses N), ∃ k ≤ #(unresolvedClasses N),
      canonicalError N j k = v := by
  classical
  constructor
  · rintro ⟨G,hG⟩
    let Q := predictionModulus N
    let S := (range Q).filter G
    have hS (p : ℕ) : p % Q ∈ S ↔ G (p % Q) := by
      have hp : p % Q < Q := Nat.mod_lt _ (predictionModulus_pos N)
      simp [S,hp]
    have heq : disagreement Q (· ∈ S) = disagreement Q G := by
      funext X
      unfold disagreement
      simp only [hS]
    have h := tendsto_disagreement_canonical N S
    rw [show predictionModulus N = Q from rfl,heq] at h
    exact ⟨_,card_filter_le _ _,_,card_le_card inter_subset_left,tendsto_nhds_unique h hG⟩
  · rintro ⟨j,hj,k,hk,rfl⟩
    have hc := canonicalMultiplicity_proof N j k hj hk
    have hp := Nat.mul_pos (Nat.choose_pos hj) (Nat.choose_pos hk)
    rw [← hc,card_pos] at hp
    obtain ⟨S,hS⟩ := hp
    obtain ⟨_,hS⟩ := mem_filter.mp hS
    exact ⟨(· ∈ S), hS ▸ tendsto_disagreement_canonical N S⟩

end RokickiConstant.PNT.ModulusTargets
