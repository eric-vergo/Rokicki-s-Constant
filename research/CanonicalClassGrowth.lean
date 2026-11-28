/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CanonicalAttainment
import Mathlib.NumberTheory.PrimesCongruentOne

/-! # Divisibility of canonical unresolved class counts -/

open Filter Finset Real
namespace RokickiConstant.PNT.ModulusTargets

/-- Adjoining the next sign multiplies the unresolved count by half the prime minus one. -/
theorem unresolvedCard_succ (n : ℕ) : #(unresolvedClasses (n+1)) =
    #(unresolvedClasses n) * ((oddPrime n - 1)/2) := by
  have hp : ¬oddPrime n ∣ predictionModulus n :=
    fun h ↦ (Nat.lt_irrefl n) (oddPrime_dvd_predictionModulus_iff.mp h)
  have hQ : predictionModulus (n+1) = predictionModulus n * oddPrime n := by
    simp [predictionModulus,prod_range_succ,mul_assoc]
  have hφ := Nat.totient_mul ((prime_oddPrime n).coprime_iff_not_dvd.mpr hp).symm
  rw [← hQ,Nat.totient_prime (prime_oddPrime n),← two_mul_card_eligibleClasses,
    ← two_mul_card_eligibleClasses,← two_pow_mul_card_unresolvedClasses,
    ← two_pow_mul_card_unresolvedClasses,pow_succ] at hφ
  have hOdd := (prime_oddPrime n).odd_of_ne_two (by
    have h₃ : 3 ≤ oddPrime n := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le n)
    omega)
  have hdiv : oddPrime n - 1 = 2 * ((oddPrime n - 1)/2) := by
    obtain ⟨r,hr⟩ := hOdd; omega
  rw [hdiv] at hφ
  have hc : (2 * (2^n * 2)) * #(unresolvedClasses (n+1)) =
      (2 * (2^n * 2)) * (#(unresolvedClasses n) * ((oddPrime n-1)/2)) := by
    linear_combination hφ
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hc

/-- Every fixed positive denominator eventually divides the number of unresolved classes. -/
theorem eventually_dvd_unresolvedCard (d : ℕ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, d ∣ #(unresolvedClasses n) := by
  obtain ⟨p,hp,hp₂,hm⟩ := Nat.exists_prime_gt_modEq_one 2 (by positivity : 2*d ≠ 0)
  have hprime := Nat.nth_count hp
  obtain ⟨j,hj⟩ : ∃ j, oddPrime j = p := by
    cases hc : Nat.count Nat.Prime p with
    | zero => rw [hc,Nat.nth_prime_zero_eq_two] at hprime; omega
    | succ j => rw [hc] at hprime; exact ⟨j,hprime⟩
  have hdiv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hm.symm
  obtain ⟨w,hw⟩ := hdiv
  have hw' : (oddPrime j-1)/2 = d*w := by rw [hj,hw,mul_assoc]; omega
  apply eventually_atTop.mpr
  refine ⟨j+1,fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rw [unresolvedCard_succ,hw']; exact dvd_mul_of_dvd_right (dvd_mul_right d w) _
  | succ n hn ih => rw [unresolvedCard_succ]; exact dvd_mul_of_dvd_left ih _

end RokickiConstant.PNT.ModulusTargets
