/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseColumnCollision
import research.CrossBaseColumnGridTargets

/-! # Mixed and constant columns of predecessors -/

namespace RokickiConstant.CrossBase.Column

/-- Every finer column in this residue class contains both bits. -/
def Mixed (L P : ℕ) (w : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ k, ∃ m : ℕ, w (j + k * L + m * P) ≠ w (j + k * L)

/-- A class is either entirely constant or mixed in every finer column. -/
def Split (L P : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ j, (∀ k, w (j + k * L) = w j) ∨ Mixed L P w j

variable {L P j : ℕ} {w u : ℕ → ℕ}

theorem split_of_sum (hw : ∀ i, w i ≤ 1)
    (h : ∀ k, w (j + k * L) + w (j + k * L + P) = w j + w (j + P)) :
    (∀ k, w (j + k * L) = w j) ∨ Mixed L P w j := by
  by_cases he : w j = w (j + P)
  · left
    intro k
    have := h k
    have := hw j
    have := hw (j + k * L)
    have := hw (j + k * L + P)
    omega
  · right
    intro k
    refine ⟨1, ?_⟩
    rw [one_mul]
    have := h k
    have := hw j
    have := hw (j + P)
    omega

theorem mixed_eq (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1)
    (hp : Function.Periodic (fun i ↦ (w i : ℤ) - u i) P)
    (hm : Mixed L P w j) (k : ℕ) : w (j + k * L) = u (j + k * L) := by
  obtain ⟨m, he⟩ := hm k
  have hh : (w (j + k * L + m * P) : ℤ) - u (j + k * L + m * P) =
      (w (j + k * L) : ℤ) - u (j + k * L) := by simpa using (hp.nat_mul m) (j + k * L)
  have := hw (j + k * L)
  have := hu (j + k * L)
  have := hw (j + k * L + m * P)
  have := hu (j + k * L + m * P)
  omega

theorem compatible (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1)
    (hp : Function.Periodic (fun i ↦ (w i : ℤ) - u i) P)
    (hs : Split L P w) (i : ℕ) :
    (w i ≤ u i ∧ w (i + L) ≤ u (i + L)) ∨ (u i ≤ w i ∧ u (i + L) ≤ w (i + L)) := by
  have := hw i
  have := hu i
  have := hu (i + L)
  rcases hs i with h | h
  · have he := h 1
    rw [one_mul] at he
    omega
  · have h₀ := mixed_eq hw hu hp h 0
    have h₁ := mixed_eq hw hu hp h 1
    simp only [zero_mul, add_zero, one_mul] at h₀ h₁
    omega

theorem mixed_next (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1) (hd : L ∣ P)
    (hp : Function.Periodic (fun i ↦ (w i : ℤ) - u i) (2 * P))
    (hm : Mixed L (2 * P) w j) : Mixed L P u j := by
  intro k
  obtain ⟨m, he⟩ := hm k
  refine ⟨m * 2, ?_⟩
  rw [mul_assoc, ← mixed_eq hw hu hp hm k]
  have h : w (j + k * L + m * (2 * P)) = u (j + k * L + m * (2 * P)) := by
    obtain ⟨a, ha⟩ := hd
    rw [show j + k * L + m * (2 * P) = j + (k + m * 2 * a) * L by rw [ha]; ring]
    exact mixed_eq hw hu hp hm _
  rwa [← h]

/-- Splitting a constant class according to a periodic paired sum either
fixes the next class or makes it mixed. Previously mixed classes persist. -/
theorem split_next (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1) (hd : L ∣ P)
    (hp : Function.Periodic (fun i ↦ (w i : ℤ) - u i) (2 * P))
    (hs : Split L (2 * P) w)
    (ht : Function.Periodic (fun i ↦ (w i : ℤ) - u i + (w (i + P) - (u (i + P) : ℤ))) L) :
    Split L P u := by
  intro j
  rcases hs j with h | h
  · apply split_of_sum hu
    intro k
    have he : (w (j + k * L) : ℤ) - u (j + k * L) +
        (w (j + k * L + P) - (u (j + k * L + P) : ℤ)) =
        (w j : ℤ) - u j + (w (j + P) - (u (j + P) : ℤ)) := by
      simpa using (ht.nat_mul k) j
    have hi : w (j + k * L + P) = w j := by
      obtain ⟨a, ha⟩ := hd
      rw [show j + k * L + P = j + (k + a) * L by rw [ha]; ring]
      exact h _
    have hj : w (j + P) = w j := by
      obtain ⟨a, ha⟩ := hd
      rw [ha, mul_comm]
      exact h _
    have := h k
    omega
  · exact .inr (mixed_next hw hu hd hp h)

end RokickiConstant.CrossBase.Column

#print axioms RokickiConstant.CrossBase.Column.split_next
