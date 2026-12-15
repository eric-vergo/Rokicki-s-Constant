/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseThirdTargets

/-! # Wrap digits for two binary streams separated by a third modulo one -/

namespace RokickiConstant.CrossBase.Third

/-- A third alternates between one and two thirds under doubling. -/
def bit (i : ℕ) : ℤ := (i % 2 : ℕ)

/-- The wrap digit records which of the two ordinary binary tails is smaller. -/
noncomputable def wrap (u v : ℕ → ℕ) (i : ℕ) : ℤ :=
  if binaryTail v i < binaryTail u i then 1 else 0

/-- Orient the pair so the second reading exceeds the first by a third modulo one. -/
structure Pair (u v : ℕ → ℕ) : Prop where
  hu : ∀ i, u i ≤ 1
  hv : ∀ i, v i ≤ 1
  left : ∀ i, binaryTail u i ∈ Set.Ioo 0 1
  right : ∀ i, binaryTail v i ∈ Set.Ioo 0 1
  third : ∀ i, 3 * (binaryTail v i - binaryTail u i) =
    1 + (bit i : ℝ) - 3 * wrap u v i

variable {u v : ℕ → ℕ}

theorem bit_succ (i : ℕ) : bit (i + 1) = 1 - bit i := by unfold bit; omega

theorem wrap_bound (u v : ℕ → ℕ) (i : ℕ) : 0 ≤ wrap u v i ∧ wrap u v i ≤ 1 := by
  unfold wrap
  split <;> omega

theorem pair_of_start (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (h₁ : ∀ i, binaryTail u i ∈ Set.Ioo 0 1) (h₂ : ∀ i, binaryTail v i ∈ Set.Ioo 0 1)
    (h : 3 * (binaryTail v 0 - binaryTail u 0) = 1 ∨
      3 * (binaryTail v 0 - binaryTail u 0) = -2) : Pair u v := by
  refine ⟨hu, hv, h₁, h₂, ?_⟩
  intro i
  induction i with
  | zero =>
    unfold wrap
    norm_num [bit]
    rcases h with h | h <;> split <;> linarith
  | succ i ih =>
    let r := 2 * wrap u v i + ((v i : ℤ) - u i) - bit i
    have hr : 3 * (binaryTail v (i + 1) - binaryTail u (i + 1)) =
        1 + (bit (i + 1) : ℝ) - 3 * r := by
      rw [binaryTail_succ hu, binaryTail_succ hv, bit_succ]
      dsimp [r]
      push_cast
      linarith
    have hb : 0 ≤ bit (i + 1) ∧ bit (i + 1) ≤ 1 := by unfold bit; omega
    have hb₀ : (0 : ℝ) ≤ bit (i + 1) := by exact_mod_cast hb.1
    have hb₁ : (bit (i + 1) : ℝ) ≤ 1 := by exact_mod_cast hb.2
    have hlo : -1 < r := by
      exact_mod_cast (show (-1 : ℝ) < r by linarith [(h₂ (i + 1)).2, (h₁ (i + 1)).1])
    have hhi : r < 2 := by
      exact_mod_cast (show (r : ℝ) < 2 by linarith [(h₂ (i + 1)).1, (h₁ (i + 1)).2])
    unfold wrap
    interval_cases r <;> split <;> norm_num at hr ⊢ <;> linarith

theorem Pair.digit (h : Pair u v) (i : ℕ) :
    (v i : ℤ) - u i = bit i - 2 * wrap u v i + wrap u v (i + 1) := by
  have hn := h.third (i + 1)
  rw [binaryTail_succ h.hu, binaryTail_succ h.hv, bit_succ] at hn
  apply Int.cast_inj (α := ℝ) |>.mp
  push_cast at hn ⊢
  linarith [h.third i]

theorem Pair.sparse (h : Pair u v) (i : ℕ) :
    (wrap u v i = 0 ∧ expansionTail 4 u i < expansionTail 4 v i) ∨
      (wrap u v i = 1 ∧ expansionTail 4 v i < expansionTail 4 u i) := by
  have hn := h.third i
  have hb : (bit i : ℝ) ≤ 1 := by
    exact_mod_cast (show bit i ≤ 1 by unfold bit; omega)
  have hb' : (0 : ℝ) ≤ bit i := by
    exact_mod_cast (show 0 ≤ bit i by unfold bit; omega)
  have hne : expansionTail 4 u i ≠ expansionTail 4 v i := by
    intro he
    have hx := binaryTail_close_of_sparseTail_close (by decide : 3 ≤ 4) h.hu h.hv 2 i
      (by rw [he, sub_self, abs_zero]; positivity)
    rw [abs_le] at hx
    unfold wrap at hn
    split at hn <;> push_cast at hn <;> linarith [hx.1, hx.2]
  rcases hne.lt_or_gt with hlt | hlt
  · have ht := binaryTail_lt_of_sparseTail_lt (by decide) h.hu h.hv (.inl h.left) hlt
    exact .inl ⟨by simp [wrap, ht.not_gt], hlt⟩
  · have ht := binaryTail_lt_of_sparseTail_lt (by decide) h.hv h.hu (.inl h.right) hlt
    exact .inr ⟨by simp [wrap, ht], hlt⟩

end RokickiConstant.CrossBase.Third
