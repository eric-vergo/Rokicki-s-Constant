/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CommonModulusRelations

/-! # Rokicki's constant and the nonsquare indicator modulo five -/

open Finset
namespace RokickiConstant

/-- The indicator of the two nonsquare residues modulo five. -/
def fiveNonsquareDigit (x : ZMod 5) : ℚ := if x = 2 ∨ x = 3 then 1 else 0

/-- The prime reading of the nonsquare indicator in its native enumeration modulo five. -/
noncomputable def fiveNonsquareReading : ℝ :=
  Real.weightedResidueConstant 5 2 fun u ↦ fiveNonsquareDigit u

private def fourDigit (x : ZMod 4) : ℚ := if x = 3 then 1 else 0

private theorem nativePrefix_eq_sum_primes {q b : ℕ} [NeZero q] (N : ℕ) (w : ZMod q → ℚ) :
    nativePrimePrefix q b (Nat.count (fun p ↦ p.Prime ∧ p.Coprime q) N) (fun u ↦ w u) =
      ∑ p ∈ (range N).filter (fun p ↦ p.Prime ∧ p.Coprime q),
        w p / b ^ (Nat.count (fun p ↦ p.Prime ∧ p.Coprime q) p + 1) := by
  let P (p : ℕ) := p.Prime ∧ p.Coprime q
  have hP := infinite_setOf_prime_and_coprime (NeZero.ne q)
  unfold nativePrimePrefix
  apply sum_bij (fun n _ ↦ coprimePrime q n)
  · intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.nth_lt_of_lt_count (mem_range.mp hn)),
      prime_coprimePrime (NeZero.ne q) n, coprime_coprimePrime (NeZero.ne q) n⟩
  · intro a _ b _ hab
    exact (coprimePrime_strictMono (NeZero.ne q)).injective hab
  · intro p hp
    obtain ⟨hpN, hpP⟩ := mem_filter.mp hp
    exact ⟨Nat.count P p, mem_range.mpr (Nat.count_strict_mono hpP (mem_range.mp hpN)),
      Nat.nth_count hpP⟩
  · intro n _
    dsimp only
    rw [coe_coprimePrimeUnit, coprimePrime, Nat.count_nth_of_infinite hP]

private theorem fourReading_eq : Real.weightedResidueConstant 4 2 (fun u ↦ fourDigit u) =
    Real.rokickiConstant := by
  apply tsum_congr
  intro n
  have h : ((coprimePrimeUnit 4 n : ZMod 4) = 3) ↔ oddPrime n % 4 = 3 := by
    rw [coe_coprimePrimeUnit, coprimePrime_four]
    exact ZMod.natCast_eq_natCast_iff' (oddPrime n) 3 4
  change ((fourDigit (coprimePrimeUnit 4 n) : ℚ) : ℝ) / 2 ^ (n + 1) =
    (Real.rokickiDigit n : ℝ) / 2 ^ (n + 1)
  simp only [fourDigit, h, Real.rokickiDigit, oddPrime, apply_ite Rat.cast,
    Rat.cast_one, Rat.cast_zero, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The exceptional primes give offsets `1/4` for the original constant and `1/2` for the
nonsquare reading, with common multiplier `1/2`. -/
theorem fourFive_commonOffsets :
    Real.rokickiConstant = 1 / 4 + (1 / 2) * Real.weightedResidueConstant 20 2
      (fun u ↦ fourDigit (ZMod.unitsMap (by decide : 4 ∣ 20) u)) ∧
    fiveNonsquareReading = 1 / 2 + (1 / 2) * Real.weightedResidueConstant 20 2
      (fun u ↦ fiveNonsquareDigit (ZMod.unitsMap (by decide : 5 ∣ 20) u)) := by
  have eval {q Q : ℕ} [NeZero q] [NeZero Q] (h : q ∣ Q) (w : ZMod q → ℚ) :
      nativePrimePrefix Q 2 (commonCutCount Q Q) ((fun u : (ZMod q)ˣ ↦ w u) ∘ ZMod.unitsMap h) =
      ∑ p ∈ (range (Q + 1)).filter (fun p ↦ p.Prime ∧ p.Coprime Q),
        w p / 2 ^ (Nat.count (fun p ↦ p.Prime ∧ p.Coprime Q) p + 1) := by
    change nativePrimePrefix Q 2 _ (fun u ↦ w ((ZMod.castHom h (ZMod q)) (u : ZMod Q))) = _
    rw [commonCutCount, nativePrefix_eq_sum_primes (w := fun x ↦ w (ZMod.castHom h (ZMod q) x))]
    simp
  constructor
  · rw [← fourReading_eq]
    have H := commonModulusTransfer (by decide : 4 ∣ 20) (by decide : 2 ≤ 2) (fun u ↦ fourDigit u)
    dsimp only [CommonModulusTransfer] at H
    have hn : nativePrimePrefix 4 2 (commonCutCount 4 20) (fun u ↦ fourDigit u) = 89 / 128 := by
      rw [commonCutCount, nativePrefix_eq_sum_primes]
      decide +kernel
    have hc : nativePrimePrefix 20 2 (commonCutCount 20 20)
        ((fun u : (ZMod 4)ˣ ↦ fourDigit u) ∘ ZMod.unitsMap (by decide : 4 ∣ 20)) = 57 / 64 := by
      rw [eval]
      decide +kernel
    rw [hn, hc, show exceptionalPrimeCount 4 20 = 1 by decide +kernel] at H
    norm_num at H ⊢
    exact H
  · unfold fiveNonsquareReading
    have H := commonModulusTransfer (by decide : 5 ∣ 20) (by decide : 2 ≤ 2)
      (fun u ↦ fiveNonsquareDigit u)
    dsimp only [CommonModulusTransfer] at H
    have hn : nativePrimePrefix 5 2 (commonCutCount 5 20)
        (fun u ↦ fiveNonsquareDigit u) = 59 / 64 := by
      rw [commonCutCount, nativePrefix_eq_sum_primes]
      decide +kernel
    have hc : nativePrimePrefix 20 2 (commonCutCount 20 20)
        ((fun u : (ZMod 5)ˣ ↦ fiveNonsquareDigit u) ∘ ZMod.unitsMap (by decide : 5 ∣ 20)) =
        27 / 32 := by
      rw [eval]
      decide +kernel
    rw [hn, hc, show exceptionalPrimeCount 5 20 = 1 by decide +kernel] at H
    norm_num at H ⊢
    exact H

/-- The two reduced residues selected modulo five are precisely its nonsquare units. -/
theorem fiveNonsquareDigit_eq_one_iff (u : (ZMod 5)ˣ) :
    fiveNonsquareDigit u = 1 ↔ ¬ IsSquare (u : ZMod 5) := by
  change _ ↔ ¬ ∃ r : ZMod 5, (u : ZMod 5) = r * r
  decide +revert +kernel

/-- One, the original constant, and the modulo-five nonsquare reading in its own native
enumeration are rationally linearly independent. -/
theorem ShiuHypothesis.linearIndependent_rokickiConstant_fiveNonsquare (H : ShiuHypothesis 20) :
    LinearIndependent ℚ ![(1 : ℝ), Real.rokickiConstant, fiveNonsquareReading] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let A (u : (ZMod 20)ˣ) := fourDigit (ZMod.unitsMap (by decide : 4 ∣ 20) u)
  let B (u : (ZMod 20)ˣ) := fiveNonsquareDigit (ZMod.unitsMap (by decide : 5 ∣ 20) u)
  let W (u : (ZMod 20)ˣ) := c 1 * A u + c 2 * B u
  have hr : ∃ r : ℚ, Real.weightedResidueConstant 20 2 W = r := by
    refine ⟨-2 * c 0 - c 1 / 2 - c 2, ?_⟩
    rw [show Real.weightedResidueConstant 20 2 W =
      (c 1 : ℝ) * Real.weightedResidueConstant 20 2 A +
      (c 2 : ℝ) * Real.weightedResidueConstant 20 2 B from
        Real.weightedResidueConstant_mul_add_mul (by decide : 2 ≤ 2) _ _ _ _]
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Rat.smul_def, mul_one] at hc
    obtain ⟨h₄, h₅⟩ := fourFive_commonOffsets
    change Real.rokickiConstant = 1 / 4 + 1 / 2 * Real.weightedResidueConstant 20 2 A at h₄
    change fiveNonsquareReading = 1 / 2 + 1 / 2 * Real.weightedResidueConstant 20 2 B at h₅
    change (c 0 : ℝ) + (c 1 : ℝ) * Real.rokickiConstant +
      (c 2 : ℝ) * fiveNonsquareReading = 0 at hc
    rw [h₄, h₅] at hc
    push_cast
    linear_combination 2 * hc
  have he := (H.exists_weightedResidueConstant_eq_ratCast_iff (by decide : 2 ≤ 2) W).mp hr
  let u := ZMod.unitOfCoprime 11 (by decide : Nat.Coprime 11 20)
  let v := ZMod.unitOfCoprime 17 (by decide : Nat.Coprime 17 20)
  have hA : A 1 = 0 ∧ A u = 1 ∧ A v = 0 := by decide +kernel
  have hB : B 1 = 0 ∧ B u = 0 ∧ B v = 1 := by decide +kernel
  have h1 : c 1 = 0 := by simpa [W, hA.1, hA.2.1, hB.1, hB.2.1] using he u 1
  have h2 : c 2 = 0 := by simpa [W, hA.1, hA.2.2, hB.1, hB.2.2] using he v 1
  intro i
  fin_cases i
  · simpa [Fin.sum_univ_three, h1, h2, Rat.smul_def] using hc
  · exact h1
  · exact h2

end RokickiConstant
