/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderExamplesTargets
import research.PrimeXorParity

/-! # Examples separating support selection from density of the retained orders -/

open Finset Filter Topology Real
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

theorem factorialOrderLaw_proof : factorialOrderLaw := by
  rw [factorialOrderLaw,normal_digits]
  apply orderSufficientLaw_proof
  intro d hd
  exact ⟨d.factorial,⟨d,rfl⟩,Nat.factorial_pos _,Nat.dvd_factorial hd le_rfl⟩

theorem deleteOrdersLaw_proof : deleteOrdersLaw := by
  intro R x
  apply orderSufficientLaw_proof
  intro d hd
  have h : R < d*(R+1) := Nat.le_mul_of_pos_left _ hd
  exact ⟨d*(R+1),h,lt_of_le_of_lt (Nat.zero_le _) h,dvd_mul_right _ _⟩

theorem twoPowersFail_proof : twoPowersFail := by
  obtain ⟨x,hx⟩ := blockSourceLaw_proof 3 (by decide)
  refine ⟨parityCode 3 x,parityCounterLaw_proof _ 3 (by decide) ?_ x hx⟩
  rintro _ _ hd ⟨k,rfl⟩
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.factorialOrderLaw_proof
#print axioms RokickiConstant.PrimeXor.deleteOrdersLaw_proof
#print axioms RokickiConstant.PrimeXor.twoPowersFail_proof
