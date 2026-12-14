/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # Separating an additional unramified square test by a rational prime -/

namespace RokickiConstant.EvenSquares

/-- A witness prime makes all the old tests squares and the additional test a nonsquare.
It needs only a square root of two, a weaker condition than eligibility. -/
theorem separating_prime {b : ℕ} (hb : 2 ≤ b) (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2)
    {q : ℕ} (hq : q.Prime) (h₂ : q ≠ 2) (hqb : ¬ q ∣ b) (h : q ∉ S) :
    ∃ p : ℕ, p.Prime ∧ p % b = 1 ∧ p % 8 = 1 ∧
       (∀ r ∈ S, (r : ZMod p) ≠ 0 ∧ IsSquare (r : ZMod p)) ∧
      ¬ IsSquare (q : ZMod p) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by
    rw [ZMod.ringChar_zmod_n]; exact h₂)
  have ha₀ : a ≠ 0 := by rintro rfl; exact ha (by simp)
  let M := (8 * b) * ∏ r ∈ S, r
  have hM : 8 * b ∣ M := dvd_mul_right _ _
  have hM₀ : M ≠ 0 := mul_ne_zero (by omega) (Finset.prod_ne_zero_iff.mpr
    fun r hr ↦ (hS r hr).1.ne_zero)
  have hcop : M.Coprime q := by
    apply Nat.Coprime.mul_left
    · have h2 := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm h₂)
      exact (show (8 : ℕ).Coprime q from h2.pow_left 3).mul_left
        (hq.coprime_iff_not_dvd.mpr hqb).symm
    · exact Nat.coprime_prod_left_iff.mpr fun r hr ↦
        (Nat.coprime_primes (hS r hr).1 hq).mpr (by rintro rfl; contradiction)
  obtain ⟨c, hc, hba⟩ := Nat.chineseRemainder hcop 1 a.val
  have hbc : c.Coprime (M * q) := by
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_of_mul_modEq_one 1 (by simpa using hc)
    · apply Nat.Coprime.symm
      apply hq.coprime_iff_not_dvd.mpr
      intro hd
      apply ha₀
      rw [← ZMod.natCast_zmod_val a, ← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hba]
      exact (ZMod.natCast_eq_zero_iff c q).mpr hd
  obtain ⟨p, _, hp, hpb⟩ := Nat.forall_exists_prime_gt_and_modEq 8
    (mul_ne_zero hM₀ hq.ne_zero) hbc
  let : Fact p.Prime := ⟨hp⟩
  have hpM := (hpb.of_dvd (dvd_mul_right M q)).trans hc
  have hp8 : p % 8 = 1 := hpM.of_dvd (dvd_trans (dvd_mul_right _ _) hM)
  have hpb' : p % b = 1 := by
    have hm := hpM.of_dvd (dvd_trans (dvd_mul_left _ _) hM)
    exact Eq.trans hm (Nat.mod_eq_of_lt hb)
  have hp4 : p % 4 = 1 := by omega
  refine ⟨p, hp, hpb', hp8, ?_, ?_⟩
  · intro r hr
    have hrp := (hS r hr).1
    let : Fact r.Prime := ⟨hrp⟩
    have hrd : r ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hr) _
    have he : (p : ZMod r) = 1 := by
      simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hpM.of_dvd hrd))
    constructor
    · rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have hpr := (Nat.prime_dvd_prime_iff_eq hp hrp).mp hd
      exact one_ne_zero (he.symm.trans ((ZMod.natCast_eq_zero_iff p r).mpr hpr.symm.dvd))
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (hS r hr).2, he]
      exact IsSquare.one
  · have he : (p : ZMod q) = a := by
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
        ((hpb.of_dvd (dvd_mul_left q M)).trans hba)).trans (ZMod.natCast_zmod_val a)
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 h₂, he]
    exact ha

/-- For b twice an odd integer, the sign of minus one is still free. -/
theorem negative_prime {b : ℕ} (hb : 2 ≤ b) (hev : Even b) (hn : ¬ 4 ∣ b) :
    ∃ p : ℕ, p.Prime ∧ p % b = 1 ∧ p % 8 = 7 := by
  obtain ⟨a, hab, ha8⟩ : ∃ a, a ≡ 1 [MOD b] ∧ a % 8 = 7 := by
    obtain ⟨n, h⟩ := hev
    by_cases h2 : b % 8 = 2
    · exact ⟨1 + 3 * b, by simp [Nat.ModEq], by omega⟩
    · exact ⟨1 + b, by simp [Nat.ModEq], by omega⟩
  have hc : a.Coprime (b * 8) := by
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_of_mul_modEq_one 1 (by simpa using hab)
    · apply Nat.coprime_of_mul_modEq_one 7
      unfold Nat.ModEq
      omega
  obtain ⟨p, _, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq 8 (by omega) hc
  exact ⟨p, hp, Eq.trans ((hpa.of_dvd (dvd_mul_right b 8)).trans hab) (Nat.mod_eq_of_lt hb),
    Eq.trans (hpa.of_dvd (dvd_mul_left 8 b)) ha8⟩

end RokickiConstant.EvenSquares
