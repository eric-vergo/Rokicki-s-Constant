/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.HarmonicFloor
import research.FoldedMass

/-! # A diagonal lower bound with one exceptional prime and a choice of cutoff -/

open Finset

namespace RokickiConstant.MarkedMoments

private theorem removedMass_le (R B : ℕ) :
    ∑ d ∈ (Icc 1 R).filter (B ∣ ·), diagonalMass d ≤
      diagonalMass B * (Real.exp 2 * harmonic R) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((quotient_sum_le (R := R) (S := Icc 1 R) (by exact Subset.rfl) B diagonalMass
      diagonalMass_nonneg).trans (diagonalMass_sum R)) (diagonalMass_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have h := diagonalMass_submult B (d/B)
  rwa [Nat.mul_div_cancel' (mem_filter.mp hd).2] at h

theorem massFloor_prime (R B : ℕ) (hp : B.Prime) :
    (1 - Real.exp 2 / ((B : ℝ) - 1)) * harmonic R ≤ ramanujanMain R B 0 := by
  have hh := harmonic_le_ramanujanMain R
  have he := removedMass_le R B
  rw [diagonalMass_squarefree hp.squarefree, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
    Nat.cast_one] at he
  rw [ramanujanMain_zero, show testModuli R 1 = Icc 1 R from
    filter_true_of_mem (fun m _ ↦ Nat.coprime_one_right m)] at hh
  rw [ramanujanMain_zero]
  change (harmonic R : ℝ) ≤ ∑ d ∈ Icc 1 R, diagonalMass d at hh
  change _ ≤ ∑ d ∈ testModuli R B, diagonalMass d
  have ht : testModuli R B = (Icc 1 R).filter fun m ↦ ¬B ∣ m := by
    ext m
    rw [testModuli, mem_filter, mem_filter, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rw [ht]
  rw [← sum_filter_add_sum_filter_not (Icc 1 R) (B ∣ ·) diagonalMass] at hh
  simp only [div_eq_mul_inv] at he ⊢
  linarith

private theorem mass_step (R B : ℕ) :
    ramanujanMain (R+1) B 0 ≤ ramanujanMain R B 0 + 1 := by
  rw [ramanujanMain_zero, ramanujanMain_zero]
  change ∑ d ∈ testModuli (R+1) B, diagonalMass d ≤ ∑ d ∈ testModuli R B, diagonalMass d + 1
  have hs : testModuli (R+1) B ⊆ insert (R+1) (testModuli R B) := by
    intro d hd
    obtain ⟨hd', hc⟩ := mem_filter.mp hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd'
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hn ↦
      mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁, by omega⟩,hc⟩)
  have hn : R+1 ∉ testModuli R B := fun h ↦
    (Nat.lt_succ_self R).not_ge (mem_Icc.mp (mem_filter.mp h).1).2
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ diagonalMass_nonneg _)).trans ?_
  rw [sum_insert hn, add_comm]
  apply add_le_add_right
  by_cases h : Squarefree (R+1)
  · rw [diagonalMass_squarefree h]
    exact div_le_self zero_le_one (by exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos R))
  · simp [diagonalMass_zero h]

theorem controlled_cutoff (R B : ℕ) (t : ℝ) (ht : 0 ≤ t) (h : t ≤ ramanujanMain R B 0) :
    ∃ r ≤ R, t ≤ ramanujanMain r B 0 ∧ ramanujanMain r B 0 ≤ t + 1 := by
  induction R with
  | zero =>
    refine ⟨0, le_rfl, h, ?_⟩
    simpa [ramanujanMain, testModuli] using (add_nonneg ht zero_le_one)
  | succ R ih =>
    by_cases hb : t ≤ ramanujanMain R B 0
    · obtain ⟨r,hr,he⟩ := ih hb
      exact ⟨r,Nat.le_succ_of_le hr,he⟩
    · exact ⟨R+1, le_rfl, h, (mass_step R B).trans (by gcongr; exact (lt_of_not_ge hb).le)⟩

theorem massFloorLaw_proof : massFloorLaw := by
  refine ⟨harmonic_le_ramanujanMain, ?_, controlled_cutoff⟩
  rintro R B (rfl | hp)
  · simpa using harmonic_le_ramanujanMain R
  · exact massFloor_prime R B hp

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.massFloorLaw_proof
