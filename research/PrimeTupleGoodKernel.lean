/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleKernelCRT
import Mathlib.Data.Nat.Squarefree

/-! # Correlations for actual affine prime tuple conditions -/

open Finset
namespace RokickiConstant.PrimeTupleSelberg

/-- Variance of a good prime with r forbidden residues. -/
noncomputable def primeVariance (r p : ℕ) : ℝ := r / ((p : ℝ) - r)

/-- A centered function of the actual shifted product in the residue ring. -/
noncomputable def primeWeight (T : Finset ℕ) (p : ℕ) (x : ZMod p) : ℝ :=
  if tupleValue T x = 0 then -1 else primeVariance T.card p

private theorem good_moments (T : Finset ℕ) {p : ℕ} [Fact p.Prime] (hp : T.card < p)
    (ht : ∀ a ∈ T, a < p) :
    (∑ x, primeWeight T p x) = 0 ∧
    (∑ x, primeWeight T p x ^ 2) = p * primeVariance T.card p := by
  let roots := univ.filter fun x : ZMod p ↦ tupleValue T x = 0
  have hr : roots.card = T.card := by
    rw [← localCount_prime_of_lt T ht, localCount_eq_card_root]
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    simp [roots]
  have H := localKernel_moments roots (by simpa [hr] using hp)
  simpa [localKernel, primeWeight, primeVariance, roots, ← hr, ZMod.card] using H

/-- The product indexed by the prime factors of one candidate sieve divisor. -/
noncomputable def divisorWeight (T : Finset ℕ) (d n : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, primeWeight T p n

noncomputable def divisorVariance (r d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, primeVariance r p

private theorem restrict_prod {A U : Finset ℕ} (h : A ⊆ U) (f : ℕ → ℝ) :
    (∏ p ∈ univ.filter (fun p : U ↦ p.val ∈ A), f p.val) = ∏ p ∈ A, f p := by
  rw [Finset.prod_filter, Finset.prod_coe_sort (f := fun p ↦ if p ∈ A then f p else 1),
    ← Finset.prod_filter]
  congr 1
  ext p
  exact mem_filter.trans ⟨And.right, fun hp ↦ ⟨h hp, hp⟩⟩

/-- The remainder per pair of squarefree divisors is no larger than d·e. -/
theorem divisorWeight_correlation (T : Finset ℕ) {d e : ℕ} (hd : Squarefree d)
    (he : Squarefree e) (hbig : ∀ p ∈ d.primeFactors ∪ e.primeFactors,
      2 * T.card < p ∧ ∀ a ∈ T, a < p) (X : ℕ) :
    ∑ n ∈ range X, divisorWeight T d n * divisorWeight T e n ≤
      (if d = e then (X : ℝ) * divisorVariance T.card d else 0) + d * e := by
  classical
  let U := d.primeFactors ∪ e.primeFactors
  have hp (p : U) : p.val.Prime := by
    rcases mem_union.mp p.property with h | h <;> exact (Nat.mem_primeFactors.mp h).1
  have (p : U) : Fact p.val.Prime := ⟨hp p⟩
  let s := univ.filter fun p : U ↦ p.val ∈ d.primeFactors
  let t := univ.filter fun p : U ↦ p.val ∈ e.primeFactors
  have hm (p : U) := good_moments T (p := p.val) (by have := (hbig p p.property).1; omega)
    (hbig p p.property).2
  have hdif (p : U) : 0 < (p.val : ℝ) - T.card := by
    have H := (hbig p p.property).1
    exact sub_pos.mpr (by exact_mod_cast (show T.card < p.val by omega))
  have gpos (p : U) : 0 ≤ primeVariance T.card p := div_nonneg (Nat.cast_nonneg _) (hdif p).le
  have ub (p : U) (x) : |primeWeight T p x| ≤ 1 := by
    unfold primeWeight
    split_ifs
    · norm_num
    · rw [abs_of_nonneg (gpos p), primeVariance, div_le_one (hdif p)]
      have h' : (2 : ℝ) * T.card < p.val := by exact_mod_cast (hbig p p.property).1
      linarith
  have hc := integerKernel_correlation (fun p : U ↦ p.val)
    (fun p q hpq ↦ (hp p).coprime_iff_not_dvd.mpr fun h ↦
      hpq (Subtype.ext (((Nat.prime_dvd_prime_iff_eq (hp p) (hp q)).mp h))))
    (fun p ↦ primeWeight T p.val) (fun p ↦ primeVariance T.card p.val)
    gpos (fun p ↦ (hm p).1) (fun p ↦ (hm p).2) ub s t X
  have hs : s = t ↔ d = e := by
    constructor
    · intro h
      have H : d.primeFactors = e.primeFactors := by
        ext p
        by_cases hU : p ∈ U
        · have h' := Finset.ext_iff.mp h ⟨p,hU⟩
          simpa [s,t] using h'
        · exact iff_of_false (fun hd ↦ hU (mem_union_left _ hd)) (fun he ↦ hU (mem_union_right _ he))
      rw [← Nat.prod_primeFactors_of_squarefree hd, ← Nat.prod_primeFactors_of_squarefree he, H]
    · rintro rfl
      rfl
  have hL : ∏ p ∈ U, p ≤ d * e := by
    have hh := prod_union_inter (s₁ := d.primeFactors) (s₂ := e.primeFactors) (f := fun p ↦ p)
    rw [Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_of_squarefree he] at hh
    apply le_trans _ hh.le
    exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp ↦
      (Nat.mem_primeFactors.mp (mem_inter.mp hp).1).1.pos)
  simp only [integerKernel, s, t] at hc
  have hsubd : d.primeFactors ⊆ U := Finset.subset_union_left
  have hsube : e.primeFactors ⊆ U := Finset.subset_union_right
  have hdw (n : ℕ) := restrict_prod hsubd (fun p ↦ primeWeight T p n)
  have hew (n : ℕ) := restrict_prod hsube (fun p ↦ primeWeight T p n)
  have hgv := restrict_prod hsubd (primeVariance T.card)
  simp_rw [hdw, hew] at hc
  rw [hgv, Finset.prod_coe_sort (f := fun p : ℕ ↦ (p : ℝ)), ← Nat.cast_prod] at hc
  change _ ≤ (if s = t then _ else _) + _ at hc
  rw [if_congr hs rfl rfl] at hc
  exact hc.trans (add_le_add_right (by exact_mod_cast hL) _)

end RokickiConstant.PrimeTupleSelberg
#print axioms RokickiConstant.PrimeTupleSelberg.divisorWeight_correlation
