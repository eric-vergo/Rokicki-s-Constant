/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.SpectrumTransferTargets
import RokickiConstantPNT.ClassErrorLaw

/-!
# The quarter example for the actual prime counts

Modulo `24` the eligible reduced classes are `1, 7, 17, 23`. On `7` and `17` the prime `3` is a
nonsquare, so the least nonresidue is `3`, which is `3` modulo `4`. On `1` and `23` the prime `3` is
a square and the least nonresidue is `3` modulo `4` with frequency `E = {2ρ}`. The rule answering
yes on `1, 7, 17` is therefore wrong on a proportion `1 - E` of the class `1` and `E` of the class
`23`, so on a quarter of the eligible primes.
-/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.PNT.ModulusTargets

/-- The modulus `24 = 8 · 3` reveals exactly the signs of `2` and `3`. -/
theorem isSignModulus_twentyFour : IsSignModulus 24 1 where
  eight_dvd := by norm_num
  oddPrime_dvd k hk := by
    rw [Nat.lt_one_iff.mp hk, oddPrime_zero]
    norm_num
  not_oddPrime_dvd k hk h := by
    have h5 : 5 ≤ oddPrime k := by
      have := oddPrime_strictMono.monotone hk
      rwa [oddPrime, Nat.nth_prime_two_eq_five] at this
    have hp := prime_oddPrime k
    have h24 : oddPrime k ∣ 2 ^ 3 * 3 := h
    rcases (Nat.Prime.dvd_mul hp).mp h24 with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by norm_num) h
      omega

private theorem isSquare_natCast_oddPrime_zero (c : ℕ) :
    IsSquare (c : ZMod (oddPrime 0)) ↔ c % 3 ≠ 2 := by
  rw [oddPrime_zero, ← ZMod.natCast_mod c 3]
  have h := Nat.mod_lt c (show 0 < 3 by norm_num)
  interval_cases c % 3 <;> decide

private theorem quarter_classes (c : ℕ) :
    (c ∈ resolvedWrongClasses 24 1 (fun c ↦ quarterRule (c % 24)) ↔ False) ∧
      (c ∈ unresolvedYesClasses 24 1 (fun c ↦ quarterRule (c % 24)) ↔ c = 1) ∧
      (c ∈ unresolvedNoClasses 24 1 (fun c ↦ quarterRule (c % 24)) ↔ c = 23) := by
  classical
  have h₁ : oddPrime 1 = 5 := Nat.nth_prime_two_eq_five
  unfold resolvedWrongClasses unresolvedYesClasses unresolvedNoClasses reducedClasses
  simp only [mem_filter, mem_range, classSign, firstMissingRule, quarterRule, Nat.lt_one_iff,
    forall_eq, exists_eq_left, isSquare_natCast_oddPrime_zero, not_lt_zero, IsEmpty.forall_iff,
    implies_true, true_and]
  simp only [oddPrime_zero, h₁]
  by_cases hc : c < 24
  · interval_cases c <;> decide
  · exact ⟨⟨fun h ↦ hc h.1, False.elim⟩, ⟨fun h ↦ absurd h.1 hc, fun h ↦ by omega⟩,
      ⟨fun h ↦ absurd h.1 hc, fun h ↦ by omega⟩⟩

/-- **The quarter example.** The rule answering yes on the classes `1, 7, 17` modulo `24` is wrong
on a proportion of the eligible primes tending to `1 / 4`. -/
theorem quarterExample_proof : quarterExample := by
  have h := tendsto_modulusDisagreement_of_isSignModulus isSignModulus_twentyFour dvd_rfl
    quarterRule
  have hR : resolvedWrongClasses 24 1 (fun c ↦ quarterRule (c % 24)) = ∅ := by
    ext c
    simpa using (quarter_classes c).1
  have hY : unresolvedYesClasses 24 1 (fun c ↦ quarterRule (c % 24)) = {1} := by
    ext c
    simpa using (quarter_classes c).2.1
  have hN : unresolvedNoClasses 24 1 (fun c ↦ quarterRule (c % 24)) = {23} := by
    ext c
    simpa using (quarter_classes c).2.2
  have hφ : Nat.totient 24 = 8 := by decide
  rw [hR, hY, hN, hφ] at h
  change Tendsto (modulusDisagreement 24 quarterRule) atTop (𝓝 (1 / 4 : ℝ))
  convert h using 2
  rw [card_empty, card_singleton, card_singleton]
  push_cast
  ring

end RokickiConstant.PNT.ModulusTargets

#print axioms RokickiConstant.PNT.ModulusTargets.quarterExample_proof
