/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftFieldTargets
import research.GapLiftRead
import research.GapLiftFilter

/-! # The common field of the original and lifted readings -/

namespace RokickiConstant.GapModel

theorem readingFieldLaw_proof : readingFieldLaw := by
  intro M N x y hx T ι τ m b hm w r c v hb hr hc
  apply eq_of_forall_ge_iff
  intro K
  have hu (i : ι) : filteredReading x (m i) (b i) (w i) ∈ K ↔
      Real.weightedResidueConstant (m i) (b i) (w i) ∈ K := by
    obtain ⟨⟨k,hk⟩,h⟩ := filteredLaw_proof hx (m i)
    exact (h k hk (b i) (hb i) (w i)).2.1 K
  have ha (j : τ) : allReading x (r j) (c j) (v j) ∈ K ↔
      allReading primes (r j) (c j) (v j) ∈ K := by
    obtain ⟨k,h⟩ := allReadingLaw_proof hx (r j) (hr j)
    rw [(h (c j) (hc j) (v j)).1]
    have shift (u : ℝ) (q : ℚ) : u + q ∈ K ↔ u ∈ K := by
      have hq : (q:ℝ) ∈ K := by simp
      exact ⟨fun hu ↦ by simpa using K.sub_mem hu hq, fun hu ↦ K.add_mem hu hq⟩
    exact shift _ _
  simp only [IntermediateField.adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff,
    SetLike.mem_coe,hu,ha]

end RokickiConstant.GapModel
