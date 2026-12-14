/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RamanujanRaceTargets
import research.TwistedDivisor

/-! # Exact diagonal and alternating estimate for the Ramanujan main term -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

theorem ramanujan_zero {r : ℕ} (hr : 0 < r) : ramanujan r 0 = r.totient := by
  have hs : ∀ n : ℕ, 0 < n → ∑ i ∈ n.divisors, (i.totient : ℝ) = n := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := fun i ↦ (i.totient : ℝ))
    (g := fun i ↦ (i : ℝ))).mp hs r hr
  rw [Nat.sum_divisorsAntidiagonal' fun x y ↦ (μ x : ℝ) * y] at h
  simpa [ramanujan, mul_comm] using h

theorem ramanujanMain_zero (R B : ℕ) :
    ramanujanMain R B 0 = ∑ r ∈ testModuli R B, (μ r : ℝ) ^ 2 / r.totient := by
  apply sum_congr rfl
  intro r hr
  have hr' := (mem_Icc.mp (mem_filter.mp hr).1).1
  rw [ramanujan_zero hr', sq (r.totient : ℝ), div_mul_eq_div_div]
  exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr hr').ne')

theorem ramanujanMain_pos_shift (R B h : ℕ) (hh : 0 < h) :
    ramanujanMain R B h = ∑ d ∈ h.divisors, ramanujanWeight R B d := by
  unfold ramanujanMain ramanujanWeight
  rw [sum_comm (s := h.divisors)]
  apply sum_congr rfl
  intro r hr
  have hr' : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
  have he : (r.divisors.filter (· ∣ h)) = h.divisors.filter (· ∣ r) := by
    ext d
    simp [Nat.mem_divisors, hh.ne', hr'.ne', and_comm]
  rw [ramanujan, ← sum_filter, ← sum_filter, he, mul_sum]

theorem ramanujanWeight_four (R B d : ℕ) (hd : 4 ∣ d) : ramanujanWeight R B d = 0 := by
  apply sum_eq_zero
  intro r _
  by_cases h : d ∣ r
  · have hn : ¬Squarefree r := fun hr ↦
      Nat.squarefree_iff_prime_squarefree.mp hr 2 Nat.prime_two (hd.trans h)
    simp [moebius_eq_zero_of_not_squarefree hn]
  · simp [h]

theorem ramanujanRaceLaw_proof : ramanujanRaceLaw := by
  intro R B H
  have he : ramanujanTriangle R B H = triangularDivisor (ramanujanWeight R B) H := by
    unfold ramanujanTriangle triangularDivisor
    apply sum_congr rfl
    intro j _
    rw [ramanujanMain_pos_shift R B _ (by omega)]
  rw [he]
  exact ⟨ramanujanMain_zero R B, ramanujanMain_pos_shift R B,
    (twistedDivisorLaw_proof _ (ramanujanWeight_four R B) H _).symm⟩

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.ramanujanRaceLaw_proof
