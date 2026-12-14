/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # Separating an additional unramified square test by a rational prime -/

namespace RokickiConstant.FortyTwoNonresidue

/-- A witness prime makes all the old tests squares and the additional test a nonsquare.
It needs only a square root of two, a weaker condition than eligibility. -/
theorem separating_prime (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2)
    {q : ℕ} (hq : q.Prime) (h₂ : q ≠ 2) (h₃ : q ≠ 3) (h₇ : q ≠ 7) (h : q ∉ S) :
    ∃ p : ℕ, p.Prime ∧ p % 168 = 1 ∧ (∀ r ∈ S, (r : ZMod p) ≠ 0 ∧ IsSquare (r : ZMod p)) ∧
      ¬ IsSquare (q : ZMod p) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by
    rw [ZMod.ringChar_zmod_n]; exact h₂)
  have ha₀ : a ≠ 0 := by rintro rfl; exact ha (by simp)
  let M := 168 * ∏ r ∈ S, r
  have hM : 168 ∣ M := dvd_mul_right _ _
  have hM₀ : M ≠ 0 := mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr
    fun r hr ↦ (hS r hr).1.ne_zero)
  have hcop : M.Coprime q := by
    apply Nat.Coprime.mul_left
    · have h168 : 168 = 2 * 2 * 2 * 3 * 7 := rfl
      rw [h168]
      simp only [Nat.coprime_mul_iff_left]
      have h2 := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm h₂)
      have h3 := (Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (Ne.symm h₃)
      have h7 := (Nat.coprime_primes (by decide : Nat.Prime 7) hq).mpr (Ne.symm h₇)
      exact ⟨⟨⟨⟨h2, h2⟩, h2⟩, h3⟩, h7⟩
    · exact Nat.coprime_prod_left_iff.mpr fun r hr ↦
        (Nat.coprime_primes (hS r hr).1 hq).mpr (by rintro rfl; contradiction)
  obtain ⟨b, hb, hba⟩ := Nat.chineseRemainder hcop 1 a.val
  have hbc : b.Coprime (M * q) := by
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_of_mul_modEq_one 1 (by simpa using hb)
    · apply Nat.Coprime.symm
      apply hq.coprime_iff_not_dvd.mpr
      intro hd
      apply ha₀
      rw [← ZMod.natCast_zmod_val a, ← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hba]
      exact (ZMod.natCast_eq_zero_iff b q).mpr hd
  obtain ⟨p, _, hp, hpb⟩ := Nat.forall_exists_prime_gt_and_modEq 168
    (mul_ne_zero hM₀ hq.ne_zero) hbc
  let : Fact p.Prime := ⟨hp⟩
  have hpM := (hpb.of_dvd (dvd_mul_right M q)).trans hb
  have hp168 : p % 168 = 1 := hpM.of_dvd hM
  have hp4 : p % 4 = 1 := by omega
  refine ⟨p, hp, hp168, ?_, ?_⟩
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

end RokickiConstant.FortyTwoNonresidue
