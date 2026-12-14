/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.FortyTwoDensity
import research.external.FortyTwoPatterns
import research.external.FortyTwoLeastTargets

/-! # The joint distribution of every finite list of distinct quadratic tests -/

open RokickiConstant.RelativePrimeDensity
namespace RokickiConstant.FortyTwoNonresidue

/-- Besides the repeated test at seven, the positive tests have full product density. -/
theorem all_squares (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 7) :
    HasDensity eligible (fun p ↦ ∀ q ∈ S, IsSquare (q : ZMod p)) ((1 / 2 : ℝ) ^ S.card) := by
  simpa [div_pow] using density_from_degree (pattern_monic S)
    (fun p ↦ ∀ q ∈ S, IsSquare (q : ZMod p)) (fun _ ↦ pattern_split S)
    (2 ^ S.card) (pattern_degree S hS)

private def mixed (S T : Finset ℕ) (p : ℕ) : Prop :=
  (∀ q ∈ S, IsSquare (q : ZMod p)) ∧ ∀ q ∈ T, ¬ IsSquare (q : ZMod p)

private theorem mixed_density (S T : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 7)
    (hT : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ 7) (hd : Disjoint S T) :
    HasDensity eligible (mixed S T) ((1 / 2 : ℝ) ^ (S.card + T.card)) := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    have he : mixed S ∅ = (fun p ↦ ∀ q ∈ S, IsSquare (q : ZMod p)) := by
      funext p; simp [mixed]
    rw [he, Finset.card_empty, Nat.add_zero]
    exact all_squares S hS
  | @insert q T hq ih =>
    rw [Finset.disjoint_insert_right] at hd
    rw [Finset.forall_mem_insert] at hT
    have hA := ih S hS hT.2 hd.2
    have hB := ih (insert q S) (by rw [Finset.forall_mem_insert]; exact ⟨hT.1, hS⟩) hT.2
      (Finset.disjoint_insert_left.mpr ⟨hq, hd.2⟩)
    have H := density_diff eligible (fun p h ↦
      ⟨fun r hr ↦ h.1 r (Finset.mem_insert_of_mem hr), h.2⟩) hA hB
    have he : (fun p ↦ mixed S T p ∧ ¬ mixed (insert q S) T p) = mixed S (insert q T) := by
      funext p
      simp only [mixed, Finset.forall_mem_insert]
      apply propext
      tauto
    rw [he, Finset.card_insert_of_notMem hd.1, Nat.add_right_comm S.card 1, pow_succ] at H
    rw [Finset.card_insert_of_notMem hq, ← Nat.add_assoc, pow_succ]
    convert H using 1
    ring

/-- All finite sign patterns have independent fair coordinates once the duplicate is removed. -/
theorem independentSquareLaw_proof : independentSquareLaw := by
  classical
  intro S hS B
  have h := mixed_density (S.filter B) (S.filter (fun r ↦ ¬ B r))
    (fun r hr ↦ hS r (Finset.mem_filter.mp hr).1) (fun r hr ↦ hS r (Finset.mem_filter.mp hr).1)
    (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2)
  rw [Finset.card_filter_add_card_filter_not] at h
  have he : mixed (S.filter B) (S.filter (fun r ↦ ¬ B r)) =
      (fun p ↦ ∀ q ∈ S, IsSquare (q : ZMod p) ↔ B q) := by
    funext p
    simp only [mixed, Finset.mem_filter]
    exact propext ⟨fun ⟨a, b⟩ q hq ↦
      ⟨fun he ↦ Classical.byContradiction fun hn ↦ b q ⟨hq, hn⟩ he, fun hb ↦ a q ⟨hq, hb⟩⟩,
      fun he ↦ ⟨fun q hq ↦ (he q hq.1).mpr hq.2,
        fun q hq hs ↦ hq.2 ((he q hq.1).mp hs)⟩⟩
  rwa [he] at h

end RokickiConstant.FortyTwoNonresidue
