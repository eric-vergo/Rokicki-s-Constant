/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MassFloorTargets
import research.MassConvolution

/-! # Grouping a finite harmonic sum by its allowed prime factors -/

open Finset

namespace RokickiConstant.MarkedMoments

private def smoothSet (S : Finset ℕ) (R : ℕ) : Finset ℕ :=
  (Icc 1 R).filter fun m ↦ m.primeFactors ⊆ S

private theorem smooth_split {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (hs : p ∉ S)
    (R : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ smoothSet (insert p S) R, f m =
    ∑ m ∈ smoothSet S R, f m +
    ∑ m ∈ smoothSet (insert p S) (R/p), f (p*m) := by
  let T := smoothSet (insert p S) (R/p)
  have he : smoothSet (insert p S) R = smoothSet S R ∪ T.image (p * ·) := by
    ext m
    rw [mem_union, mem_image]
    constructor
    · intro hm
      obtain ⟨hm', hsub⟩ := mem_filter.mp hm
      obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm'
      by_cases hd : p ∣ m
      · right
        obtain ⟨k,rfl⟩ := hd
        have hk : 0 < k := Nat.pos_of_ne_zero (by intro he; simp [he] at hm₁)
        refine ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk, (Nat.le_div_iff_mul_le hp.pos).mpr
          (by rwa [mul_comm])⟩, ?_⟩,rfl⟩
        exact (Nat.primeFactors_mono (dvd_mul_left k p) (Nat.ne_of_gt hm₁)).trans hsub
      · left
        refine mem_filter.mpr ⟨hm', fun q hq ↦ ?_⟩
        exact (mem_insert.mp (hsub hq)).resolve_left fun h ↦
          hd (h ▸ Nat.dvd_of_mem_primeFactors hq)
    · rintro (hm | ⟨k,hk,rfl⟩)
      · exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.trans (subset_insert _ _)⟩
      · obtain ⟨hk', hsub⟩ := mem_filter.mp hk
        obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk'
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hk₁, ?_⟩, ?_⟩
        · rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hp.pos).mp hk₂
        · rw [Nat.primeFactors_mul hp.ne_zero (Nat.ne_of_gt hk₁), hp.primeFactors]
          exact union_subset (singleton_subset_iff.mpr (mem_insert_self _ _))
            hsub
  have hdis : Disjoint (smoothSet S R) (T.image (p * ·)) := by
    refine disjoint_left.mpr fun m hm h ↦ ?_
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact hs ((mem_filter.mp hm).2 (hp.mem_primeFactors (dvd_mul_right _ _)
      (Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hm).1).1)))
  rw [he, sum_union hdis, sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h)]

private noncomputable def smoothH (S : Finset ℕ) (R : ℕ) : ℝ :=
  ∑ m ∈ smoothSet S R, (m : ℝ)⁻¹

private theorem smoothH_split {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (hs : p ∉ S)
    (R : ℕ) : smoothH (insert p S) R =
      smoothH S R + (p : ℝ)⁻¹ * smoothH (insert p S) (R/p) := by
  unfold smoothH
  rw [smooth_split hp hs, mul_sum]
  simp [mul_comm]

private theorem smoothH_bound {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (hs : p ∉ S)
    (R : ℕ) : (p : ℝ)⁻¹ * smoothH (insert p S) R ≤ diagonalMass p * smoothH S R := by
  have ht : smoothH (insert p S) (R/p) ≤ smoothH (insert p S) R := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
    intro m hm
    obtain ⟨hm',hsub⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm').1,
      (mem_Icc.mp hm').2.trans (Nat.div_le_self _ _)⟩, hsub⟩
  have he := smoothH_split hp hs R
  have h₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h₂ : (0 : ℝ) < (p : ℝ)-1 := by linarith
  have h₃ : (0 : ℝ) < p := by linarith
  rw [diagonalMass_squarefree hp.squarefree, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
    Nat.cast_one]
  field_simp at he ⊢
  linarith

private theorem smoothH_le_mass (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (R : ℕ) :
    smoothH S R ≤ ∑ m ∈ smoothSet S R, diagonalMass m := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    apply sum_le_sum
    intro m hm
    obtain ⟨hm',hsub⟩ := mem_filter.mp hm
    have he := Nat.primeFactors_eq_empty.mp (subset_empty.mp hsub)
    have hm₁ := (mem_Icc.mp hm').1
    have hm₂ : m = 1 := by omega
    simp [hm₂, diagonalMass]
  | @insert p S hs ih =>
    have hp := hS p (mem_insert_self _ _)
    have hi := ih (fun q hq ↦ hS q (mem_insert_of_mem hq))
    rw [smoothH_split hp hs, smooth_split hp hs]
    refine add_le_add (hi R) ((smoothH_bound hp hs _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (hi (R/p)) (diagonalMass_nonneg _)).trans ?_
    rw [mul_sum]
    have he : ∑ m ∈ smoothSet S (R/p), diagonalMass p * diagonalMass m =
        ∑ m ∈ smoothSet S (R/p), diagonalMass (p*m) := by
      apply sum_congr rfl
      intro m hm
      have hc : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun hd ↦
        hs ((mem_filter.mp hm).2 (hp.mem_primeFactors hd
          (Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hm).1).1)))
      exact (diagonalMass_mult.2 hc).symm
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ diagonalMass_nonneg _)
    intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.trans (subset_insert _ _)⟩

theorem harmonic_le_ramanujanMain (R : ℕ) :
    (harmonic R : ℝ) ≤ ramanujanMain R 1 0 := by
  have h := smoothH_le_mass R.factorial.primeFactors
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) R
  have he : smoothSet R.factorial.primeFactors R = Icc 1 R := by
    apply filter_true_of_mem
    intro m hm
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    exact Nat.primeFactors_mono (Nat.dvd_factorial h₁ h₂) (Nat.factorial_ne_zero _)
  unfold smoothH at h
  rw [he] at h
  rw [ramanujanMain_zero]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [show testModuli R 1 = Icc 1 R from filter_true_of_mem (fun m _ ↦ Nat.coprime_one_right m)]
  exact h

end RokickiConstant.MarkedMoments
