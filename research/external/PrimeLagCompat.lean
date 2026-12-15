/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq

/-! # Squarefreeness of the radical on Lean 4.33 -/

namespace RokickiConstant.MarkedMoments

theorem lag_radical (n : ℕ) : Squarefree (∏ p ∈ n.primeFactors, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hp' hq').mpr hne)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).squarefree

theorem lag_lcm {d e i v : ℕ} :
    i ≡ v [MOD d] ∧ i ≡ v [MOD e] ↔ i ≡ v [MOD d.lcm e] :=
  ⟨fun h ↦ Nat.mod_lcm h.1 h.2,
    fun h ↦ ⟨h.of_dvd (Nat.dvd_lcm_left d e),h.of_dvd (Nat.dvd_lcm_right d e)⟩⟩

end RokickiConstant.MarkedMoments
