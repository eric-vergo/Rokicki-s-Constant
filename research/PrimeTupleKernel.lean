/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleLocalCounts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A finite orthogonal square sieve for tuple translates -/

open Finset
namespace RokickiConstant.PrimeTupleSelberg

/-- Local centered weight at a prime with r distinct roots among p classes. -/
noncomputable def localKernel {α : Type*} [DecidableEq α] (roots : Finset α)
    (g : ℝ) (x : α) : ℝ := if x ∈ roots then -1 else g

/-- The exact first and second moments of a prime-coordinate sieve weight. -/
theorem localKernel_moments {α : Type*} [Fintype α] [DecidableEq α] (roots : Finset α)
    (h : roots.card < Fintype.card α) :
    let g : ℝ := roots.card / ((Fintype.card α : ℝ) - roots.card)
    (∑ x, localKernel roots g x) = 0 ∧
    (∑ x, localKernel roots g x ^ 2) = Fintype.card α * g := by
  classical
  let g : ℝ := roots.card / ((Fintype.card α : ℝ) - roots.card)
  have hdiff : (Fintype.card α : ℝ) - roots.card ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  have split (f : ℝ → ℝ) : ∑ x, f (localKernel roots g x) =
      roots.card * f (-1) + ((Fintype.card α : ℝ) - roots.card) * f g := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ roots)]
    have A : univ.filter (· ∈ roots) = roots := by ext; simp
    have B : univ.filter (fun x ↦ x ∉ roots) = rootsᶜ := by ext; simp
    rw [A, B]
    have fA := sum_congr (s₁ := roots) rfl fun x hx ↦
      show f (localKernel roots g x) = f (-1) by simp [localKernel, hx]
    have fB := sum_congr (s₁ := rootsᶜ) rfl fun x hx ↦
      show f (localKernel roots g x) = f g by simp [localKernel, mem_compl.mp hx]
    rw [fA, fB]
    simp [card_compl, Nat.cast_sub roots.card_le_univ]
  constructor
  · rw [show ∑ x, localKernel roots g x = _ from split id]
    dsimp [g]
    field_simp
    ring
  · rw [split (· ^ 2)]
    dsimp [g]
    field_simp
    ring

/-- Orthogonality on the full product of residue rings. Each coordinate
present in exactly one kernel has zero mean; the diagonal factors exactly. -/
theorem productKernel_orthogonality {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ i, Fintype (R i)] (u : ∀ i, R i → ℝ) (g : ι → ℝ)
    (h₁ : ∀ i, ∑ x, u i x = 0)
    (h₂ : ∀ i, ∑ x, u i x ^ 2 = Fintype.card (R i) * g i) (s t : Finset ι) :
    ∑ x : ∀ i, R i, (∏ i, if i ∈ s then u i (x i) else 1) *
      (∏ i, if i ∈ t then u i (x i) else 1) =
      if s = t then (∏ i, (Fintype.card (R i) : ℝ)) * ∏ i ∈ s, g i else 0 := by
  classical
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (x : R i) ↦
    (if i ∈ s then u i x else 1) * (if i ∈ t then u i x else 1))]
  split_ifs with h
  · subst t
    calc
      _ = ∏ i, ((Fintype.card (R i) : ℝ) * (if i ∈ s then g i else 1)) := by
        apply prod_congr rfl
        intro i hi
        by_cases hs : i ∈ s <;> simp [hs, ← sq, h₂]
      _ = _ := by rw [prod_mul_distrib]; simp
  · have witness : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra! he
      exact h (Finset.ext he)
    obtain ⟨i, hi⟩ := witness
    apply prod_eq_zero (mem_univ i)
    by_cases hs : i ∈ s
    · have ht : i ∉ t := fun ht ↦ hi (iff_of_true hs ht)
      simp [hs, ht, h₁]
    · have ht : i ∈ t := by by_contra ht; exact hi (iff_of_false hs ht)
      simp [hs, ht, h₁]

/-- A nonnegative complete-period mean and a pointwise upper bound of one
give an absolute one-period error for the unnormalized upper estimate. -/
theorem sum_periodic_le_mean_add_period {d : ℕ} (hd : 0 < d) (f : ℕ → ℝ)
    (per : ∀ n, f (n + d) = f n) (hub : ∀ n, f n ≤ 1) (c : ℝ) (hc : 0 ≤ c)
    (hmean : ∑ n ∈ range d, f n = d * c) (X : ℕ) :
    ∑ n ∈ range X, f n ≤ X * c + d := by
  have shift (b n : ℕ) : f (d * b + n) = f n := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, show d * b + d + n = d * b + n + d by omega, per, ih]
  have blocks (b : ℕ) : ∑ n ∈ range (d * b), f n = (d * b : ℕ) * c := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp only [shift, hmean, Nat.cast_add, add_mul]
  let q := X / d
  let r := X % d
  have hX : X = d * q + r := (Nat.div_add_mod X d).symm
  have hrem : ∑ n ∈ range r, f n ≤ r := by
    simpa using sum_le_sum (s := range r) (g := fun _ ↦ (1 : ℝ)) (fun n _ ↦ hub n)
  conv_lhs => rw [hX, sum_range_add, blocks]
  simp only [shift]
  have hb : ((d*q : ℕ) : ℝ) ≤ X := by exact_mod_cast (show d*q ≤ X by omega)
  have hr : (r : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt X hd).le
  exact add_le_add (mul_le_mul_of_nonneg_right hb hc) (hrem.trans hr)

/-- A square sieve with diagonal complete-period means. Each pair has error
at most E in its unnormalized partial sum; every selected start sees the same
positive kernel sum. -/
theorem square_sieve_bound {α : Type*} [DecidableEq α] (D : Finset α) (S : Finset ℕ)
    (X : ℕ) (u : α → ℕ → ℝ) (g : α → ℝ) (E : ℝ) (hS : S ⊆ range X)
    (hs : ∀ n ∈ S, ∀ d ∈ D, u d n = g d)
    (hcor : ∀ d ∈ D, ∀ e ∈ D, ∑ n ∈ range X, u d n * u e n ≤
      (if d = e then (X : ℝ) * g d else 0) + E) :
    (S.card : ℝ) * (∑ d ∈ D, g d) ^ 2 ≤
      X * (∑ d ∈ D, g d) + (D.card : ℝ)^2 * E := by
  classical
  calc
    _ = ∑ n ∈ S, (∑ d ∈ D, u d n) ^ 2 := by
      rw [← nsmul_eq_mul]
      apply Eq.trans (sum_const _).symm
      apply sum_congr rfl
      intro n hn
      rw [sum_congr rfl (fun d hd ↦ hs n hn d hd)]
    _ ≤ ∑ n ∈ range X, (∑ d ∈ D, u d n)^2 :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ sq_nonneg _)
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ range X, u d n * u e n := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ((if d = e then X * g d else 0) + E) :=
      sum_le_sum fun d hd ↦ sum_le_sum fun e he ↦ hcor d hd e he
    _ = _ := by
      simp [sum_add_distrib, sum_ite_eq, mul_sum, sq, mul_assoc]

end RokickiConstant.PrimeTupleSelberg

#print axioms RokickiConstant.PrimeTupleSelberg.productKernel_orthogonality
#print axioms RokickiConstant.PrimeTupleSelberg.square_sieve_bound
