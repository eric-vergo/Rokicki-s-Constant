/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSupport
import research.PrimeLagBandPattern
import research.PrimeLagBandLocal
import research.FoldedMass
import research.HarmonicFloor

/-! # Bounding the complete and truncated positive prime values -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {y : ℕ} {B : Finset ℕ}

noncomputable def euler (B : Finset ℕ) := ∏ p ∈ B, (1 + g p)

theorem all_prime (p) (hp : p ∈ allPrimes y) : Nat.Prime p := (mem_filter.mp hp).2

theorem first_local {p : ℕ} (hp : p.Prime) : localTerm p 1 = g p :=
  if_neg (fun h ↦ hp.ne_one (Nat.dvd_one.mp h))

theorem diag_prime {p : ℕ} (hp : p.Prime) : diagonalMass p = g p := by
  rw [diagonalMass_squarefree hp.squarefree,Nat.totient_prime hp,Nat.cast_sub hp.one_le,
    Nat.cast_one]
  rfl

theorem diag_prod (hb : ∀ p ∈ B, Nat.Prime p) :
    diagonalMass (period B) = ∏ p ∈ B, localTerm p 1 := by
  rw [← diagonalMass_mult.prod_primeFactors (period_squarefree hb),
    show (period B).primeFactors = B from Nat.primeFactors_prod hb]
  exact prod_congr rfl fun p hp ↦ (diag_prime (hb p hp)).trans (first_local (hb p hp)).symm

theorem euler_formula (hb : ∀ p ∈ B, Nat.Prime p) :
    euler B = ∏ p ∈ B, (p:ℝ)/(p-1) := by
  refine prod_congr rfl fun p hp ↦ ?_
  have hd : 0 < (p:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (hb p hp).one_lt)
  unfold g
  field_simp
  ring

theorem euler_divisors (hb : ∀ p ∈ B, Nat.Prime p) :
    euler B = ∑ r ∈ (period B).divisors, diagonalMass r := by
  rw [← diagonalMass_mult.prodPrimeFactors_one_add_of_squarefree (period_squarefree hb),
    show (period B).primeFactors = B from Nat.primeFactors_prod hb]
  exact prod_congr rfl fun p hp ↦ by rw [diag_prime (hb p hp)]

private theorem small_divides {d : ℕ} (h : Squarefree d) (hd : d ≤ y) :
    d ∣ period (allPrimes y) := by
  have hu : d.primeFactors ⊆ allPrimes y := by
    intro p hp
    have h₁ := Nat.prime_of_mem_primeFactors hp
    have h₂ := Nat.le_of_dvd h.ne_zero.bot_lt (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁.two_le,h₂.trans hd⟩,h₁⟩
  calc
    d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree h).symm
    _ ∣ period (allPrimes y) := prod_dvd_prod_of_subset _ _ _ hu

theorem log_le_euler (y : ℕ) : log y ≤ euler (allPrimes y) := by
  have hh : log y ≤ (harmonic y:ℝ) := by
    simpa using log_le_harmonic_floor (y:ℝ) (Nat.cast_nonneg _)
  refine hh.trans ((harmonic_le_ramanujanMain y).trans ?_)
  rw [ramanujanMain_zero,euler_divisors all_prime]
  change (∑ d ∈ testModuli y 1, diagonalMass d) ≤ _
  rw [← sum_filter_of_ne (p := Squarefree) (fun d _ h ↦ by
    by_contra hn
    exact h (diagonalMass_zero hn))]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ diagonalMass_nonneg _)
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
  exact Nat.mem_divisors.mpr ⟨small_divides h₂ (mem_Icc.mp (mem_filter.mp h₁).1).2,
    (period_squarefree all_prime).ne_zero⟩

theorem test_one_le {y : ℕ} (hy : 1 ≤ y) (b : ℕ) :
    test y b 1 ≤ exp 2 * (1 + log (y^(2*b+2):ℕ)) := by
  let R := y^(2*b+2)
  refine le_trans (b := ramanujanMain R 1 0) ?_ ((foldedMassLaw_proof.2.1 R 1).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log R) (exp_pos _).le))
  rw [test_expand,ramanujanMain_zero]
  change _ ≤ ∑ d ∈ testModuli R 1, diagonalMass d
  let f := fun s : Fin (y+1) → Finset ℕ ↦ period (selected s)
  refine le_trans (b := ∑ d ∈ (selections y b).image f, diagonalMass d) ?_ ?_
  · rw [sum_image part_unique]
    exact le_of_eq (sum_congr rfl fun s hs ↦
      (diag_prod (fun p hp ↦ all_prime p (selected_sub hs hp))).symm)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ diagonalMass_nonneg _)
  intro d hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  have h₁ : 0 < f s := (period_squarefree (fun p hp ↦ all_prime p (selected_sub hs hp))).ne_zero.bot_lt
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,selected_bound hy hs⟩,Nat.coprime_one_right _⟩

end RokickiConstant.MarkedMoments.Lag.Band
