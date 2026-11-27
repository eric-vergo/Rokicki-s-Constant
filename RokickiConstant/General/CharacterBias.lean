/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Aggregating consecutive-prime bias coefficients for even characters

For a prime modulus, the two sums in equations (1.1) and (1.2) of Lemke Oliver and
Soundararajan, together with their reversal symmetry, determine the sum of the second-order
coefficients over every pair of sign-invariant character fibers. The three identities
are explicit premises on the coefficient matrix. The prime-count asymptotic is conjectural.

Source: Lemke Oliver and Soundararajan, *Unexpected biases in the distribution of
consecutive primes*, arXiv:1603.03720.
-/

open Finset

namespace RokickiConstant

/-- Sum of a matrix over two invariant finite sets, from its symmetric part. -/
theorem sum_bias_of_invariant_classes {α : Type*} [DecidableEq α]
    (σ : α ≃ α) (A B : Finset α)
    (hA : A.map σ.toEmbedding = A) (hB : B.map σ.toEmbedding = B)
    (c : α → α → ℝ) (m t : ℝ)
    (hop : ∀ a ∈ A, ∀ b ∈ B, c (σ a) (σ b) = c b a)
    (hsym : ∀ a ∈ A, ∀ b ∈ B, c a b + c b a = (1 - if a = b then m else 0) * t) :
    (∑ a ∈ A, ∑ b ∈ B, c a b) = (A.card * (B.card : ℝ) - m * (A ∩ B).card) * t / 2 := by
  classical
  have hchange : (∑ a ∈ A, ∑ b ∈ B, c (σ a) (σ b)) = ∑ a ∈ A, ∑ b ∈ B, c a b := by
    nth_rw 2 [← hA]
    nth_rw 2 [← hB]
    simp
  have hrev : (∑ a ∈ A, ∑ b ∈ B, c b a) = ∑ a ∈ A, ∑ b ∈ B, c a b := by
    rw [← hchange]
    exact sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ (hop a ha b hb).symm
  have hpair : (∑ a ∈ A, ∑ b ∈ B, (c a b + c b a)) =
      (A.card * (B.card : ℝ) - m * (A ∩ B).card) * t := by
    simp_rw [sum_congr rfl (fun a ha ↦ sum_congr rfl (fun b hb ↦ hsym a ha b hb))]
    simp_rw [← Finset.sum_mul, sum_sub_distrib]
    congr 1
    simp [Finset.sum_ite_eq, Finset.sum_ite_mem, mul_comm]
  simp_rw [sum_add_distrib, hrev] at hpair
  linarith
/-- Reduced residues on which a Dirichlet character takes the specified value. -/
noncomputable def characterResidues {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℂ) :
    Finset (ZMod q) := by
  classical
  exact univ.filter fun a ↦ IsUnit a ∧ χ a = u

private theorem map_neg_characterResidues {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.Even) (u : ℂ) :
    (characterResidues χ u).map (Equiv.neg (ZMod q)).toEmbedding = characterResidues χ u := by
  classical
  ext a
  simp [characterResidues, hχ.eval_neg]

/-- For an even character modulo a prime, the sum of the second-order coefficients is
`log (2 * π / p)` times the corresponding sum of the first-order coefficients. -/
theorem sum_even_character_bias {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (hχ : χ.Even) (u v : ℂ) (c : ZMod p → ZMod p → ℝ)
    (hop : ∀ a b, IsUnit a → IsUnit b → c (-a) (-b) = c b a)
    (hdiag : ∀ a, IsUnit a → c a a = (1 - (p - 1 : ℝ)) * Real.log (2 * Real.pi / p) / 2)
    (hoff : ∀ a b, IsUnit a → IsUnit b → a ≠ b → c a b + c b a = Real.log (2 * Real.pi / p)) :
    (∑ a ∈ characterResidues χ u, ∑ b ∈ characterResidues χ v, c a b) =
      ((characterResidues χ u).card * ((characterResidues χ v).card : ℝ) -
        (p - 1 : ℝ) * ((characterResidues χ u) ∩ (characterResidues χ v)).card) *
        Real.log (2 * Real.pi / p) / 2 := by
  classical
  apply sum_bias_of_invariant_classes (Equiv.neg _) _ _ (map_neg_characterResidues χ hχ u)
    (map_neg_characterResidues χ hχ v)
  · intro a ha b hb
    exact hop a b (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
  · intro a ha b hb
    by_cases h : a = b
    · subst b
      simp only [ite_true, hdiag a (mem_filter.mp ha).2.1]
      ring
    · simp only [h, ↓reduceIte, sub_zero, one_mul]
      exact hoff a b (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1 h

end RokickiConstant
