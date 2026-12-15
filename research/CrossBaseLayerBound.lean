/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLayers

/-! # The first possible size of a denominator meeting three layers -/

namespace RokickiConstant.CrossBase.Layers

variable {Q p : ℕ}

private theorem ne_two (ho : Odd Q) (hd : p ∣ Q) : p ≠ 2 := by
  obtain ⟨k, hk⟩ := ho
  rintro rfl
  omega

private theorem low_order (hp : p.Prime) (h₂ : p ≠ 2) (hlt : p < 193) :
    ∃ m : ℕ, Odd m ∧ p ∣ 4 ^ (8 * m) - 1 := by
  by_cases he : p = 97
  · exact ⟨3, by decide, by rw [he]; decide⟩
  have hn : ¬ 32 ∣ p - 1 := by
    rintro ⟨k, hk⟩
    have := hp.two_le
    have h : k ≤ 5 := by omega
    interval_cases k <;> norm_num at hk <;>
      first | omega | (rw [hk] at hp; revert hp; decide +kernel)
  obtain ⟨a, m, hm, ha⟩ := Nat.exists_eq_two_pow_mul_odd (by have := hp.two_le; omega : p - 1 ≠ 0)
  have h₄ : a ≤ 4 := by
    by_contra! h
    exact hn (ha.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 5 ≤ a)) m)
  have hd : p - 1 ∣ 2 * (8 * m) := by
    rw [ha, ← mul_assoc]
    exact mul_dvd_mul (pow_dvd_pow 2 h₄) (dvd_refl m)
  have hh : p ∣ 2 ^ (p - 1) - 1 := by
    rw [← Nat.totient_prime hp]
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).mpr h₂.symm)).symm
  refine ⟨m, hm, ?_⟩
  simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using
    hh.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)

/-- A prime in layer four or above cannot occur below 193. -/
theorem large_prime {k L : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hk : 4 ≤ k)
    (hd : p ∣ layer L k) : 193 ≤ p := by
  by_contra! h
  obtain ⟨m, hm, h₁⟩ := low_order hp h₂ h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hdiv : 8 * m ∣ (2 ^ k * L) * m :=
    mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3 ≤ k)) _) (dvd_refl _)
  have h₂' := h₁.trans (Nat.pow_sub_one_dvd_pow_sub_one 4 hdiv)
  have h₃ : p ∣ 4 ^ ((2 ^ k * L) * m) + 1 := by
    rw [layer] at hd
    rw [pow_mul]
    exact hd.trans (by simpa using hm.nat_add_dvd_pow_add_pow (4 ^ (2 ^ k * L)) 1)
  have h₄ := Nat.dvd_sub h₃ h₂'
  have h₅ : 1 ≤ 4 ^ ((2 ^ k * L) * m) := Nat.one_le_pow _ _ (by decide)
  rw [show 4 ^ ((2 ^ k * L) * m) + 1 - (4 ^ ((2 ^ k * L) * m) - 1) = 2 by omega] at h₄
  exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₄)

/-- Distinct smaller odd primes contribute at least three times five. -/
theorem lower_bound (ho : Odd Q) (h : threeLayers Q) : 2895 ≤ Q := by
  obtain ⟨L, i, j, k, p, q, r, -, -, -, hk, hp, hq, hr, hpq, hqr, hpr,
    hpQ, hqQ, hrQ, -, -, hrk⟩ := h
  have hd : p * q * r ∣ Q := by
    have h₁ := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpQ hqQ
    exact (((Nat.coprime_primes hp hr).mpr hpr).mul_left
      ((Nat.coprime_primes hq hr).mpr hqr)).mul_dvd_of_dvd_of_dvd h₁ hrQ
  have h₁ : 15 ≤ p * q := by
    have := ne_two ho hpQ
    have := ne_two ho hqQ
    have := hp.two_le
    have := hq.two_le
    have hp₄ : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    have hq₄ : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hq
    rcases (show 5 ≤ p ∨ 5 ≤ q by omega) with h | h
    · exact Nat.mul_le_mul h (by omega : 3 ≤ q)
    · exact Nat.mul_le_mul (by omega : 3 ≤ p) h
  exact (Nat.mul_le_mul h₁ (large_prime hr (ne_two ho hrQ) hk hrk)).trans
    (Nat.le_of_dvd ho.pos hd)

end RokickiConstant.CrossBase.Layers

#print axioms RokickiConstant.CrossBase.Layers.lower_bound
