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
    (ht : localCount T p p = T.card) :
    (∑ x, primeWeight T p x) = 0 ∧
    (∑ x, primeWeight T p x ^ 2) = p * primeVariance T.card p := by
  let roots := univ.filter fun x : ZMod p ↦ tupleValue T x = 0
  have hr : roots.card = T.card := by
    rw [← ht, localCount_eq_card_root]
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

/-- For centered factors on the prime residue rings the CRT error is at most
the product of the two squarefree indices, uniformly in the local functions. -/
theorem squarefreeKernel_correlation (u : (p : ℕ) → ZMod p → ℝ) (g : ℕ → ℝ)
    {d e : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (hloc : ∀ p ∈ d.primeFactors ∪ e.primeFactors, ∀ hp : Fact p.Prime,
      letI := hp
      0 ≤ g p ∧ (∑ x, u p x) = 0 ∧ (∑ x, u p x ^ 2) = p * g p ∧ ∀ x, |u p x| ≤ 1)
    (X : ℕ) :
    ∑ n ∈ range X, (∏ p ∈ d.primeFactors, u p n) * (∏ p ∈ e.primeFactors, u p n) ≤
      (if d = e then (X : ℝ) * ∏ p ∈ d.primeFactors, g p else 0) + d*e := by
  classical
  let U := d.primeFactors ∪ e.primeFactors
  have hp (p : U) : p.val.Prime := by
    rcases mem_union.mp p.property with h | h <;> exact (Nat.mem_primeFactors.mp h).1
  have (p : U) : Fact p.val.Prime := ⟨hp p⟩
  let s := univ.filter fun p : U ↦ p.val ∈ d.primeFactors
  let t := univ.filter fun p : U ↦ p.val ∈ e.primeFactors
  have hc := integerKernel_correlation (fun p : U ↦ p.val)
    (fun p q hpq ↦ (hp p).coprime_iff_not_dvd.mpr fun h ↦
      hpq (Subtype.ext (((Nat.prime_dvd_prime_iff_eq (hp p) (hp q)).mp h))))
    (fun p ↦ u p.val) (fun p ↦ g p.val)
    (fun p ↦ (hloc p p.property ⟨hp p⟩).1) (fun p ↦ (hloc p p.property ⟨hp p⟩).2.1)
    (fun p ↦ (hloc p p.property ⟨hp p⟩).2.2.1) (fun p ↦ (hloc p p.property ⟨hp p⟩).2.2.2) s t X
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
  have hdw (n : ℕ) := restrict_prod hsubd (fun p ↦ u p n)
  have hew (n : ℕ) := restrict_prod hsube (fun p ↦ u p n)
  have hgv := restrict_prod hsubd g
  simp_rw [hdw, hew] at hc
  rw [hgv, Finset.prod_coe_sort (f := fun p : ℕ ↦ (p : ℝ)), ← Nat.cast_prod] at hc
  change _ ≤ (if s = t then _ else _) + _ at hc
  rw [if_congr hs rfl rfl] at hc
  exact hc.trans (add_le_add_right (by exact_mod_cast hL) _)

/-- The local cardinality condition suffices even for shifts larger than p. -/
theorem divisorWeight_correlation_of_localCount (T : Finset ℕ) {d e : ℕ} (hd : Squarefree d)
    (he : Squarefree e) (hbig : ∀ p ∈ d.primeFactors ∪ e.primeFactors,
      2 * T.card < p ∧ localCount T p p = T.card) (X : ℕ) :
    ∑ n ∈ range X, divisorWeight T d n * divisorWeight T e n ≤
      (if d = e then (X : ℝ) * divisorVariance T.card d else 0) + d * e := by
  apply squarefreeKernel_correlation (primeWeight T) (primeVariance T.card) hd he
  intro p hp inst
  let := inst
  have H := hbig p hp
  have hdiff : 0 < (p : ℝ) - T.card :=
    sub_pos.mpr (by exact_mod_cast (show T.card < p by omega))
  have hm := good_moments T (p := p) (by omega) H.2
  have hg : 0 ≤ primeVariance T.card p := div_nonneg (Nat.cast_nonneg _) hdiff.le
  refine ⟨hg, hm.1, hm.2, fun x ↦ ?_⟩
  unfold primeWeight
  split_ifs
  · norm_num
  · rw [abs_of_nonneg hg, primeVariance, div_le_one hdiff]
    have h' : (2 : ℝ) * T.card < p := by exact_mod_cast H.1
    linarith

/-- The remainder per pair of squarefree divisors is no larger than d·e. -/
theorem divisorWeight_correlation (T : Finset ℕ) {d e : ℕ} (hd : Squarefree d)
    (he : Squarefree e) (hbig : ∀ p ∈ d.primeFactors ∪ e.primeFactors,
      2 * T.card < p ∧ ∀ a ∈ T, a < p) (X : ℕ) :
    ∑ n ∈ range X, divisorWeight T d n * divisorWeight T e n ≤
      (if d = e then (X : ℝ) * divisorVariance T.card d else 0) + d * e := by
  apply divisorWeight_correlation_of_localCount T hd he
  intro p hp
  have hprime : Fact p.Prime := by
    rcases mem_union.mp hp with h|h <;> exact ⟨(Nat.mem_primeFactors.mp h).1⟩
  exact ⟨(hbig p hp).1, localCount_prime_of_lt T (hbig p hp).2⟩

end RokickiConstant.PrimeTupleSelberg
#print axioms RokickiConstant.PrimeTupleSelberg.divisorWeight_correlation
