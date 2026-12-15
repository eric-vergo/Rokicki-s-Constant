/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorParityLimit
import research.PrimeXorBlockSource
import research.PrimeXorOrderForward

/-! # Classification of support sizes in the single prime XOR limit -/

open Finset Filter Topology
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

theorem parityCounterLaw_proof : parityCounterLaw := by
  intro S s hs hm x hx
  have hp : 0 < s := by omega
  refine ⟨parity_not_normal hp hx,order_of_selected ?_⟩
  intro I hi hI
  exact parity_bias_zero hp hx (fun hd ↦ hm _ (card_pos.mpr hi) hd hI)

theorem orderLaw_proof : orderLaw := by
  intro S
  refine ⟨?_,orderSufficientLaw_proof S⟩
  intro h d hd
  by_contra hu
  have hs : 2 ≤ 2*d := by omega
  have hm (k : ℕ) (hk : 0 < k) (hu' : 2*d ∣ k) : k ∉ S := by
    intro hk'
    exact hu ⟨k,hk',hk,dvd_trans (dvd_mul_left _ _) hu'⟩
  obtain ⟨x,hx⟩ := blockSourceLaw_proof _ hs
  obtain ⟨hn,ht⟩ := parityCounterLaw_proof _ _ hs hm x hx
  exact hn ((h _).mpr ht)

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.parityCounterLaw_proof
#print axioms RokickiConstant.PrimeXor.orderLaw_proof
