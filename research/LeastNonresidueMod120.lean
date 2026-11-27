/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstantPNT.LeastNonresiduePrediction

/-! # The four unresolved classes modulo 120 -/

open Filter Topology Real
namespace RokickiConstant.PNT

private theorem predictionModulus_two_check : predictionModulus 2 = 120 := by
  have h1 : oddPrime 1 = 5 := Nat.nth_prime_two_eq_five
  norm_num [predictionModulus, Finset.prod_range_succ, oddPrime_zero, h1]

/-- Exactly four reduced residue classes modulo 120 leave all three of 2, 3 and 5 as squares. -/
theorem isUnresolvedClass_two_iff (c : ℕ) :
    IsUnresolvedClass 2 c ↔ c = 1 ∨ c = 49 ∨ c = 71 ∨ c = 119 := by
  let f (c : ℕ) := c.Coprime 120 ∧ (c % 8 = 1 ∨ c % 8 = 7) ∧
    ((∃ x : ZMod 3, (c : ZMod 3) = x * x) ↔ ¬c % 4 = 3) ∧
    (∃ x : ZMod 5, (c : ZMod 5) = x * x)
  have table : ∀ a : Fin 120, f a ↔ a.val = 1 ∨ a.val = 49 ∨ a.val = 71 ∨ a.val = 119 := by
    dsimp [f]
    decide +kernel
  unfold IsUnresolvedClass
  rw [predictionModulus_two_check]
  by_cases hc : c < 120
  · simp only [hc, true_and]
    rw [← table ⟨c, hc⟩]
    apply and_congr_right
    intro _
    let sign (r : ℕ) := IsSquare (c : ZMod r) ↔ ¬(c % 4 = 3 ∧ r % 4 = 3)
    have h1 : oddPrime 1 = 5 := Nat.nth_prime_two_eq_five
    have hsign : (∀ i ≤ 2, classSign c i) ↔ classSign c 0 ∧ sign 3 ∧ sign 5 := by
      constructor
      · intro h
        have h3 : sign (oddPrime 0) := h 1 (by decide)
        have h5 : sign (oddPrime 1) := h 2 (by decide)
        exact ⟨h 0 (by decide), oddPrime_zero ▸ h3, h1 ▸ h5⟩
      · rintro ⟨h2, h3, h5⟩ i hi
        interval_cases i
        · exact h2
        · exact (show sign (oddPrime 0) by simpa only [oddPrime_zero] using h3)
        · exact (show sign (oddPrime 1) by simpa only [h1] using h5)
    rw [hsign]
    norm_num [classSign, sign, IsSquare]
  · simp only [hc, false_and, false_iff]
    omega

private theorem binaryTail_two_eq : binaryTail rokickiDigit 2 = 4 * rokickiConstant - 2 := by
  rw [binaryTail_succ rokickiDigit_le_one 1, binaryTail_succ rokickiDigit_le_one 0, binaryTail_zero]
  norm_num [rokickiConstant, rokickiDigit, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  ring

/-- Inside each of the four unresolved classes modulo 120, the target proportion tends to 4ρ−2. -/
theorem tendsto_leastNonresidue_mod120 {c : ℕ} (hc : c = 1 ∨ c = 49 ∨ c = 71 ∨ c = 119) :
    Tendsto (fun X ↦ (primeCount (fun p ↦ p % 120 = c ∧ leastNonresidue p % 4 = 3) X : ℝ) /
      primeCount (· % 120 = c) X) atTop (𝓝 (4 * rokickiConstant - 2)) := by
  have h := tendsto_predictionModulus_binaryTail ((isUnresolvedClass_two_iff c).mpr hc)
  rw [predictionModulus_two_check] at h
  convert h using 2
  exact binaryTail_two_eq.symm

/-- On the eligible residues, knowing the residue modulo 4M determines the residue modulo 8M
for every odd M. -/
theorem eligible_modEq_iff {p q M : ℕ} (hM : Odd M)
    (hp : p % 8 = 1 ∨ p % 8 = 7) (hq : q % 8 = 1 ∨ q % 8 = 7) :
    p ≡ q [MOD 4 * M] ↔ p ≡ q [MOD 8 * M] := by
  constructor
  · intro h
    have h4 : p ≡ q [MOD 4] := h.of_dvd (dvd_mul_right 4 M)
    have h8 : p ≡ q [MOD 8] := by
      change p % 4 = q % 4 at h4
      change p % 8 = q % 8
      omega
    have hcop : Nat.Coprime 8 M := hM.coprime_two_left.pow_left 3
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨h8, h.of_dvd (dvd_mul_left M 4)⟩
  · exact fun h ↦ h.of_dvd (mul_dvd_mul_right (by decide : 4 ∣ 8) M)

/-- The exact limiting error after learning the square signs of three and five. -/
theorem optimalError_two_eq : optimalError 2 = 3 / 4 - rokickiConstant := by
  have hnext : oddPrime 2 = 7 := Nat.nth_prime_three_eq_seven
  have ht := (half_lt_binaryTail_iff 2).mpr (by rw [hnext])
  rw [optimalError, min_eq_right (by linarith), binaryTail_two_eq]
  ring

/-- Lift an eligible residue modulo 60 to its eligible representative modulo 120. -/
def liftEligible60 (c : ℕ) : ℕ :=
  if c % 8 = 1 ∨ c % 8 = 7 then c else c + 60

private theorem liftEligible60_mod (p : ℕ) (h : p % 8 = 1 ∨ p % 8 = 7) :
    liftEligible60 (p % 60) = p % 120 := by
  unfold liftEligible60
  split_ifs <;> omega

/-- The rule on residues modulo 60 attains the exact two-test error among eligible primes. -/
theorem tendsto_disagreement_mod60 :
    Tendsto (fun X ↦ (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
      (optimalRule 2 (liftEligible60 (p % 60)) ↔ ¬leastNonresidue p % 4 = 3)) X : ℝ) /
      primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X) atTop (𝓝 (3 / 4 - rokickiConstant)) := by
  have h := tendsto_disagreement_optimalRule 2
  rw [predictionModulus_two_check, optimalError_two_eq] at h
  refine h.congr fun X ↦ ?_
  congr 2
  apply primeCount_congr
  intro p hp
  refine and_congr_right fun h2p ↦ and_congr_right fun h2r ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  have hs := isSquare_of_lt_leastNonresidue (p := p) (by decide : 0 < 2) h2r
  change IsSquare (2 : ZMod p) at hs
  rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)] at hs
  rw [liftEligible60_mod p (by omega)]

/-- Every residue rule modulo 60 has limiting lower error at least 3/4 − ρ. -/
theorem eventually_lt_disagreement_mod60 (G : ℕ → Prop) {b : ℝ} (hb : b < 3 / 4 - rokickiConstant) :
    ∀ᶠ X in atTop, b < (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
      (G (p % 60) ↔ ¬leastNonresidue p % 4 = 3)) X : ℝ) /
        primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X := by
  rw [← optimalError_two_eq] at hb
  have h := eventually_lt_disagreement 2 (fun c ↦ G (c % 60)) hb
  simpa only [predictionModulus_two_check, Nat.mod_mod_of_dvd _ (by decide : 60 ∣ 120)] using h

end RokickiConstant.PNT

#print axioms RokickiConstant.PNT.tendsto_leastNonresidue_mod120
#print axioms RokickiConstant.PNT.eligible_modEq_iff

#print axioms RokickiConstant.PNT.tendsto_disagreement_mod60
#print axioms RokickiConstant.PNT.eventually_lt_disagreement_mod60
