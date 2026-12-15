/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseColumnTargets

/-! # A mixed column cannot survive the last nonzero difference -/

namespace RokickiConstant.CrossBase.Column

theorem lastColumnCollision_proof : lastColumnCollision := by
  intro w u j L hL hw hu hi hi' hg hj hk hs
  have h (i : ℕ) : ∃ a : ℤ, 3 * (binaryTail w i - binaryTail u i) = a := by
    induction i with
    | zero => exact hg
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨2 * a - 3 * ((w i : ℤ) - u i), ?_⟩
      rw [binaryTail_succ hw, binaryTail_succ hu]
      push_cast
      linarith
  choose a ha using h
  have step (i : ℕ) : a (i + 1) = 2 * a i - 3 * ((w i : ℤ) - u i) := by
    have e : (a (i + 1) : ℝ) = 2 * a i - 3 * ((w i : ℝ) - u i) := by
      rw [← ha, ← ha, binaryTail_succ hw, binaryTail_succ hu]
      ring
    exact_mod_cast e
  have bound (i : ℕ) : -3 ≤ a i ∧ a i ≤ 3 := by
    have hx := binaryTail_mem_Icc hw i
    have hy := binaryTail_mem_Icc hu i
    exact_mod_cast (show (-3 : ℝ) ≤ a i ∧ (a i : ℝ) ≤ 3 by
      constructor <;> linarith [ha i, hx.1, hx.2, hy.1, hy.2])
  by_contra hne
  have hnd (i : ℕ) : ¬ 3 ∣ a i := by
    induction i with
    | zero =>
      have h₁ : -3 < a 0 := by
        exact_mod_cast (show (-3 : ℝ) < a 0 by linarith [ha 0, hi.1, hi'.2])
      have h₂ : a 0 < 3 := by
        exact_mod_cast (show (a 0 : ℝ) < 3 by linarith [ha 0, hi.2, hi'.1])
      intro hd
      have h₀ : a 0 = 0 := by omega
      apply hne
      have h := ha 0
      rw [h₀, Int.cast_zero] at h
      linarith
    | succ i ih =>
      rw [step]
      omega
  have hodd (k : ℕ) : 3 ∣ a j + a (j + (2 * k + 1)) := by
    induction k with
    | zero =>
      simp only [mul_zero, zero_add, step]
      omega
    | succ k ih =>
      rw [show j + (2 * (k + 1) + 1) = j + (2 * k + 1) + 1 + 1 by omega, step, step]
      omega
  obtain ⟨k, hL⟩ := hL
  have hdiv := hodd k
  rw [← hL] at hdiv
  have hz (i : ℕ) (he : w i = u i) : a i = 1 ∨ a i = -1 := by
    have := bound (i + 1)
    have := hnd i
    have := step i
    omega
  have := hz j hj
  have := hz (j + L) hk
  have := step j
  have := step (j + L)
  have := step (j + 1)
  have := step (j + L + 1)
  have := bound (j + 1 + 1)
  have := bound (j + L + 1 + 1)
  omega

end RokickiConstant.CrossBase.Column

#print axioms RokickiConstant.CrossBase.Column.lastColumnCollision_proof
