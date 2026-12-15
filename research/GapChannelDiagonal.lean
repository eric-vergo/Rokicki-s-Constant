/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelChoice

/-! # A code realizing a prescribed mixture of rationality and independence -/

namespace RokickiConstant.GapModel
namespace Channel

lemma select (K : Subfield ℝ) [Countable K] (A : Set ℕ) (F : Code → ℕ → ℝ)
    (ht : ∀ b : ℕ, 2 ≤ b → ∀ d e, (∀ k ≤ b, d k = e k) → F d b = F e b)
    (hv : ∀ b : ℕ, 2 ≤ b → ∀ d, ∃ l r : ℝ, l < r ∧ ∀ y ∈ Set.Icc l r,
      ∃ u : ℕ → ℕ, F (Function.update d b u) b = y) :
    ∃ d, ∀ b, 2 ≤ b → good K A (F d) b := by
  have h (b : ℕ) (d : Code) : ∃ u, 2 ≤ b → good K A (F (Function.update d b u)) b := by
    by_cases hb : 2 ≤ b
    · obtain ⟨l,r,hl,hr⟩ := hv b hb d
      obtain ⟨u,hu⟩ := choose_step K A F ht b hb d hl hr
      exact ⟨u,fun _ ↦ hu⟩
    exact ⟨0,fun hp ↦ (hb hp).elim⟩
  choose pick hp using h
  let state : ℕ → Code := Nat.rec 0 fun b d ↦ Function.update d b (pick b d)
  let z : Code := fun b ↦ pick b (state b)
  have he (b i : ℕ) (hi : i < b) : state b i = z i := by
    induction b with
    | zero => omega
    | succ b ih =>
      change Function.update (state b) b (pick b (state b)) i = z i
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · rw [Function.update_of_ne h.ne]
        exact ih h
      rw [h,Function.update_self]
  refine ⟨z,fun b hb ↦ ?_⟩
  exact (good_congr K A (f := F (state (b+1))) (g := F z) (b := b)
    hb (fun i hi₂ hi ↦ ht i hi₂ _ _ fun j hj ↦ he (b+1) j (by omega))).mp (hp b (state b) hb)

end Channel

end RokickiConstant.GapModel
