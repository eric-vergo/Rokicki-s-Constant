/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregating consecutive-prime bias coefficients

For a prime modulus, the two sums in equations (1.1) and (1.2) of Lemke Oliver and
Soundararajan, together with their reversal symmetry, determine the sum of the second-order
coefficients over every pair of sign-invariant character fibers. The three identities
are explicit premises on the coefficient matrix. For a binary partition, the zero row sums
of the rank expression (2.20) determine the directed coefficients without a parity hypothesis.
The prime-count asymptotic is conjectural.

Source: Lemke Oliver and Soundararajan, *Unexpected biases in the distribution of
consecutive primes*, arXiv:1603.03720.
-/

open Finset

namespace RokickiConstant

section Pairs

variable {α : Type*} [DecidableEq α]

/-- Summing the symmetric part determines the combined contributions of a cell and its reverse. -/
theorem sum_bias_symmetric_pair (A B : Finset α) (c : α → α → ℝ) (m t : ℝ)
    (hsym : ∀ a ∈ A, ∀ b ∈ B, c a b + c b a = (1 - if a = b then m else 0) * t) :
    (∑ a ∈ A, ∑ b ∈ B, c a b) + (∑ b ∈ B, ∑ a ∈ A, c b a) =
      (A.card * (B.card : ℝ) - m * (A ∩ B).card) * t := by
  rw [Finset.sum_comm (s := B) (t := A)]
  simp_rw [← sum_add_distrib]
  rw [sum_congr rfl (fun a ha ↦ sum_congr rfl (fun b hb ↦ hsym a ha b hb))]
  simp_rw [← Finset.sum_mul, sum_sub_distrib]
  congr 1
  simp [Finset.sum_ite_eq, Finset.sum_ite_mem, mul_comm]

/-- The sum from one part of a binary partition to its complement follows from the diagonal
block and the zero row sums. -/
theorem sum_bias_binary_cut (A B : Finset α) (hd : Disjoint A B) (c : α → α → ℝ) (t : ℝ)
    (hrow : ∀ a ∈ A, ∑ b ∈ A ∪ B, c a b = 0)
    (hsym : ∀ a ∈ A, ∀ b ∈ A, c a b + c b a =
      (1 - if a = b then ((A ∪ B).card : ℝ) else 0) * t) :
    (∑ a ∈ A, ∑ b ∈ B, c a b) = (A.card : ℝ) * B.card * t / 2 := by
  have hsum := sum_bias_symmetric_pair A A c ((A ∪ B).card : ℝ) t hsym
  rw [inter_self, card_union_of_disjoint hd, Nat.cast_add] at hsum
  have hzero : (∑ a ∈ A, ∑ b ∈ A, c a b) + (∑ a ∈ A, ∑ b ∈ B, c a b) = 0 := by
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro a ha
    rw [← sum_union hd, hrow a ha]
  linarith only [hsum, hzero]

end Pairs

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
  have hpair := sum_bias_symmetric_pair A B c m t hsym
  rw [Finset.sum_comm (s := B) (t := A), hrev] at hpair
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

section Ordered

variable {α : Type*} [Fintype α] {m : ℕ} [NeZero m]

/-- The coefficient `c₂ / q` in (2.20), expressed in cyclic rank order.
For the arithmetic application, `idx` enumerates the reduced residues in increasing order,
`m = φ(q)`, and `S a b` is the constant of Proposition 2.1 at the difference `b - a`. -/
noncomputable def losPairCoefficient (idx : α ≃ Fin m) (S : α → α → ℝ) (a b : α) : ℝ :=
  ((m - 1 : ℝ) / 2 - ((idx b - (idx a + 1) : Fin m) : ℕ)) / m + S a b -
    (∑ j, S a j) / m - (∑ i, S i b) / m + (∑ i, ∑ j, S i j) / (m : ℝ) ^ 2

/-- Each row of the rank expression sums to zero, for every input matrix. -/
theorem sum_losPairCoefficient (idx : α ≃ Fin m) (S : α → α → ℝ) (a : α) :
    ∑ b, losPairCoefficient idx S a b = 0 := by
  classical
  have hm : m ≠ 0 := NeZero.ne _
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hc : Fintype.card α = m := (Fintype.card_congr idx).trans (Fintype.card_fin m)
  have hindices : (∑ b, (((idx b - (idx a + 1) : Fin m) : ℕ) : ℝ)) * 2 = (m : ℝ) * (m - 1) := by
    have hre := Equiv.sum_comp (idx.trans (Equiv.subRight (idx a + 1)))
      (fun i : Fin m ↦ ((i : ℕ) : ℝ))
    rw [show (∑ b, (((idx b - (idx a + 1) : Fin m) : ℕ) : ℝ)) =
        ∑ i : Fin m, ((i : ℕ) : ℝ) from hre]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ))]
    have hr := congrArg (fun n : ℕ ↦ (n : ℝ)) (sum_range_id_mul_two m)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_one] using hr
  simp only [losPairCoefficient, sum_add_distrib, sum_sub_distrib, ← sum_div]
  simp only [sum_const, card_univ, hc, nsmul_eq_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun b i ↦ S i b)]
  field_simp
  nlinarith only [hindices]

/-- The directed sum across a binary partition for the actual rank expression. The symmetric
prime-modulus identities on the first part suffice. -/
theorem sum_losPairCoefficient_binary_cut [DecidableEq α] (idx : α ≃ Fin m) (S : α → α → ℝ)
    (A B : Finset α) (hd : Disjoint A B) (hu : A ∪ B = univ) (q t : ℝ)
    (hsym : ∀ a ∈ A, ∀ b ∈ A, q * losPairCoefficient idx S a b + q * losPairCoefficient idx S b a =
      (1 - if a = b then (m : ℝ) else 0) * t) :
    (∑ a ∈ A, ∑ b ∈ B, q * losPairCoefficient idx S a b) = (A.card : ℝ) * B.card * t / 2 := by
  apply sum_bias_binary_cut A B hd (fun a b ↦ q * losPairCoefficient idx S a b) t
  · intro a _
    rw [hu, ← mul_sum, sum_losPairCoefficient, mul_zero]
  · rw [hu, card_univ, Fintype.card_congr idx, Fintype.card_fin]
    exact hsym

end Ordered

end RokickiConstant
