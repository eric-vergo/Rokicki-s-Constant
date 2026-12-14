/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionPathTargets

/-! # Distinct prefixes give private updates in every finite projection -/

open Filter Topology Real
namespace RokickiConstant.SparseDeletion

theorem prefix_separation {x y : ℕ → ℕ} (h : x ≠ y) :
    ∀ᶠ n in atTop, prefixLabel x n ≠ prefixLabel y n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  filter_upwards [eventually_gt_atTop i] with n hn
  exact fun he ↦ hi (congrFun (Encodable.encode_injective he) (⟨i, hn⟩ : Fin n))

theorem private_prefix (S : Set (ℕ → ℕ)) (hS : S.Finite) (x : ℕ → ℕ) :
    ∃ᶠ k in atTop, follows x k ∧ ∀ y ∈ S, y ≠ x → ¬ follows y k := by
  have ha : ∀ᶠ n in atTop, ∀ y ∈ S, y ≠ x → prefixLabel x n ≠ prefixLabel y n := by
    refine hS.eventually_all.mpr fun y _ ↦ ?_
    by_cases hy : y = x
    · exact Eventually.of_forall fun _ hh ↦ (hh hy).elim
    exact (prefix_separation (Ne.symm hy)).mono fun _ h _ ↦ h
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, h⟩ := (ha.and (eventually_ge_atTop N)).exists
  refine ⟨n.pair (prefixLabel x n), h.trans (Nat.left_le_pair _ _), by simp [follows], ?_⟩
  intro y hy hxy
  simpa [follows] using hn y hy hxy

theorem pathLaw_proof : pathLaw :=
  ⟨selector_sparse _, fun _ ↦ selector_sparse _,
    selector_family follows (fun S hS x _ ↦ private_prefix S hS x)⟩

end RokickiConstant.SparseDeletion
