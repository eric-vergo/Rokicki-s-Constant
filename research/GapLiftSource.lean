/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftSourceTargets
import research.GapLiftField
import research.GapLiftIndependent

/-! # The countable field containing the true sums and both residue families -/

namespace RokickiConstant.GapModel

lemma residueSources_countable : residueSources.Countable := by
  refine Set.countable_iUnion fun m ↦ Set.countable_iUnion fun b ↦
    Set.Countable.union ?_ (Set.countable_range _)
  let f := fun u : Fin (m+1) → ℚ ↦ allReading primes (m+1) (b+2)
    (fun i ↦ u (Fin.ofNat (m+1) i))
  refine (Set.countable_range f).mono ?_
  rintro _ ⟨w,rfl⟩
  refine ⟨fun j ↦ w j.val,?_⟩
  simp only [f,allReading,Fin.val_ofNat,Nat.mod_mod]

private lemma original_mem (T : Set ℝ) (m : ℕ) [NeZero m] (b : ℕ) (hb : 2 ≤ b) :
    (∀ w, allReading primes m b w ∈ sourceField T) ∧
    (∀ w, Real.weightedResidueConstant m b w ∈ sourceField T) := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m-1,by have := NeZero.pos m; omega⟩
  obtain ⟨c,rfl⟩ : ∃ c : ℕ, b = c + 2 := ⟨b-2,by omega⟩
  have hs {v : ℝ} (hv : v ∈ residueSources) : v ∈ sourceField T :=
    IntermediateField.mem_adjoin_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Or.inr hv)))
  constructor
  · exact fun w ↦ hs (Set.mem_iUnion₂.mpr ⟨r,c,Or.inl ⟨w,rfl⟩⟩)
  · exact fun w ↦ hs (Set.mem_iUnion₂.mpr ⟨r,c,Or.inr ⟨w,rfl⟩⟩)

theorem sourceFieldLaw_proof : sourceFieldLaw := by
  intro T hT
  constructor
  · apply Cardinal.mk_le_aleph0_iff.mp
    apply (IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    exact max_le (max_le Cardinal.mk_le_aleph0 ((((hT.union
      (Set.countable_range _)).union residueSources_countable).insert _).insert _).le_aleph0)
      le_rfl
  intro M N x y hx m hm b hb
  obtain ⟨ha,hf⟩ := original_mem T m b hb
  constructor
  · intro w
    obtain ⟨k,h⟩ := allReadingLaw_proof hx m (NeZero.pos m)
    have hr (q : ℚ) : (q:ℝ) ∈ sourceField T := by simp
    rw [(h b hb w).1]
    exact (sourceField T).add_mem (ha w) (hr _)
  · intro w
    obtain ⟨⟨k,hk⟩,h⟩ := filteredLaw_proof hx m
    exact ((h k hk b hb w).2.1 _).mpr (hf w)

theorem separatedLaw_proof : separatedLaw := by
  intro M N hm
  obtain ⟨q,hq,hd,h⟩ := independentRationalLaw_proof M N hm
  refine ⟨q,hq,hd,?_⟩
  intro T hT
  obtain ⟨hc,hr⟩ := sourceFieldLaw_proof T hT
  let _ : Countable (sourceField T).toSubfield := hc
  obtain ⟨x,hx,hf,he,hi⟩ := h (sourceField T).toSubfield
  exact ⟨x,hx,hf,he,hr hx,hi⟩

end RokickiConstant.GapModel
