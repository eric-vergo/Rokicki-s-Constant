/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseColumnPath

/-! # Paired digits at the first predecessor -/

namespace RokickiConstant.CrossBase.Column

open CoprimeGrid

variable {x : ℕ → ℕ → ℕ} {s : ℤ} {c : ℝ} {a L N : ℕ}

private theorem start {H : ℕ} (h : Path H s c x) (hx : ∀ j, x 0 j = 0)
    (hs : s = 1 ∨ s = -1) (hg : ∃ a : ℤ, (4 ^ N + 1) * (4 ^ L - 1) * c = a) :
    Function.Periodic (pair (x 0) (x 1) N) L ∧ Split L N (x 1) := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := h.edge 0
  have hz : expansionTail 4 (x 0) 0 = 0 := by simp [expansionTail, hx]
  rw [show binaryTail (x 0) 0 = 0 by simp [binaryTail, hx]] at hb
  have hp : Function.Periodic (pair (x 0) (x 1) N) L := by
    apply sparse_period (h.digit _) (h.digit _) (fun i ↦ .inl (by simp [hx]))
    refine ⟨s * (a + (4 ^ N + 1) * (4 ^ L - 1) * b), ?_⟩
    rw [hz]
    rcases hs with rfl | rfl <;> push_cast at * <;> norm_num at * <;>
      linarith [congrArg (fun y : ℝ ↦ (4 ^ N + 1) * (4 ^ L - 1) * y) hb]
  refine ⟨hp, fun j ↦ split_of_sum (h.digit 1) ?_⟩
  intro k
  have he : pair (x 0) (x 1) N (j + k * L) = pair (x 0) (x 1) N j := by
    simpa using (hp.nat_mul k) j
  simp only [pair, hx, Nat.cast_zero] at he
  omega

set_option maxHeartbeats 500000 in
/-- A mixed class survives all refinements. Without such a class the
whole first predecessor has odd period. Both cases force fifteenths. -/
theorem first (h : Path (2 * (2 ^ a * L)) s c x) (hx : ∀ j, x 0 j = 0)
    (hs : s = 1 ∨ s = -1) (hL : Odd L)
    (hg : ∃ b : ℤ, (4 ^ (2 ^ a * L) + 1) * (4 ^ L - 1) * c = b) :
    ∃ z : ℤ, 15 * c = z := by
  obtain ⟨ht, hsp⟩ := start h hx hs hg
  have h₀ : binaryTail (x 0) 0 = 0 := by simp [binaryTail, hx]
  have hy : expansionTail 4 (x 1) 0 = expansionTail 4 (x 2) 0 := by
    by_cases hm : ∃ j, Mixed L (2 ^ a * L) (x 1) j
    · obtain ⟨j, hj⟩ := hm
      have hpos : 0 < 2 * (2 ^ a * L) := by have := hL.pos; positivity
      exact sparseTail_eq_of_binaryTail_eq_of_periodic (by decide : 3 ≤ 4)
        hpos (h.digit 1) (h.digit 2) (h.period 1) (h.interior 0)
        (merge h hpos hs hL a 0 (by simp) hsp hj ht)
    · have hp : Function.Periodic (x 1) L := by
        intro j
        simpa using ((hsp j).resolve_right (fun h ↦ hm ⟨j, h⟩) 1)
      obtain ⟨a, ha⟩ := binaryTail_grid_of_periodic (h.digit _) hp
      have hd : GridAt L (binaryTail (x 0) 0 - binaryTail (x 1) 0) :=
        ⟨-a, by rw [h₀]; push_cast; linarith⟩
      exact sparse_difference_zero (h.digit _) (h.digit _) hL
        (transfer hs hd (h.edge 0) (h.edge 1))
  obtain ⟨b, hb⟩ := h.edge 0
  obtain ⟨m, hm⟩ := h.edge 1
  rw [h₀, hy] at hb
  obtain ⟨z, hz⟩ := (alternating_of_third (h.digit 1) (h.interior 0)
    (n := m - b) (by push_cast; linarith)).2
  rw [hy] at hz
  refine ⟨-15 * b - s * z, ?_⟩
  push_cast
  linear_combination -15 * hb - (s : ℝ) * hz

end RokickiConstant.CrossBase.Column

#print axioms RokickiConstant.CrossBase.Column.first
