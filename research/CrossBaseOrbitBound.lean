/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOrbitSieve
import research.CrossBaseLayerBound

/-! # Excluding high prime factors below 641 by signed differences -/

namespace RokickiConstant.CrossBase.Orbit

variable {p L k Q : ℕ}

/-- Powers of two in the exponent of a negating rotation are inherited
by the multiplicative group order. -/
theorem prime_pow_dvd (hp : p.Prime) (h₂ : p ≠ 2)
    (hd : p ∣ layer L (k + 1)) : 2 ^ (k + 2) ∣ p - 1 := by
  obtain ⟨a, m, hm, ha⟩ := Nat.exists_eq_two_pow_mul_odd (by have := hp.two_le; omega : p - 1 ≠ 0)
  by_cases h : k + 2 ≤ a
  · exact ha.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _
  have hd' : p - 1 ∣ 2 * (2 ^ k * L) * m := by
    rw [ha, ← mul_assoc, ← pow_succ']
    exact mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : a ≤ k + 1)) L) (dvd_refl _)
  have h₀ : p ∣ 2 ^ (p - 1) - 1 := by
    rw [← Nat.totient_prime hp]
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).mpr h₂.symm)).symm
  have h₁ := h₀.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd')
  have h₃ : p ∣ 2 ^ (2 * (2 ^ k * L) * m) + 1 := by
    rw [layer] at hd
    rw [pow_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    exact hd.trans (by simpa using hm.nat_add_dvd_pow_add_pow (4 ^ (2 ^ k * L)) 1)
  have h₄ := Nat.dvd_sub h₃ h₁
  have h₅ : 1 ≤ 2 ^ (2 * (2 ^ k * L) * m) := Nat.one_le_two_pow
  rw [show 2 ^ (2 * (2 ^ k * L) * m) + 1 - (2 ^ (2 * (2 ^ k * L) * m) - 1) = 2
    by omega] at h₄
  exact (h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₄)).elim

private theorem small_prime (hp : p.Prime) (h₂ : p ≠ 2) (hlt : p < 641)
    (hk : 4 ≤ k) (hd : p ∣ layer L k) : p = 193 ∨ p = 449 := by
  have hl := Layers.large_prime hp h₂ hk hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h₃₂ : 32 ∣ p - 1 :=
    (pow_dvd_pow 2 (by omega : 5 ≤ k + 2)).trans (prime_pow_dvd hp h₂ hd)
  have hlow (m : ℕ) (hm : Odd m) (h : p ∣ 4 ^ (8 * m) - 1) : False := by
    have hv : 8 * m ∣ (2 ^ k * L) * m :=
      mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3 ≤ k)) _) (dvd_refl _)
    have h₁ := h.trans (Nat.pow_sub_one_dvd_pow_sub_one 4 hv)
    have h₂' : p ∣ 4 ^ ((2 ^ k * L) * m) + 1 := by
      rw [layer] at hd
      rw [pow_mul]
      exact hd.trans (by simpa using hm.nat_add_dvd_pow_add_pow (4 ^ (2 ^ k * L)) 1)
    have h₃ := Nat.dvd_sub h₂' h₁
    have h₄ : 1 ≤ 4 ^ ((2 ^ k * L) * m) := Nat.one_le_pow _ _ (by decide)
    rw [show 4 ^ ((2 ^ k * L) * m) + 1 - (4 ^ ((2 ^ k * L) * m) - 1) = 2 by omega] at h₃
    exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₃)
  obtain ⟨b, hb⟩ := h₃₂
  have hmin : 6 ≤ b := by omega
  have hmax : b ≤ 19 := by omega
  interval_cases b <;> norm_num at hb <;> first
    | omega
    | exact (hlow 1 (by decide) (by rw [hb]; decide)).elim
    | exact (hlow 11 (by decide) (by rw [hb]; decide)).elim
    | exact (hlow 9 (by decide) (by rw [hb]; decide)).elim
    | exfalso; rw [hb] at hp; revert hp; decide +kernel

theorem lower_bound (ho : Odd Q) (h : threeLayers Q)
    (hf : ∀ q R n, Q = q * R → R ∣ 4 ^ n - 1 → Q ∣ 4 ^ n - 1 ∨ signedOrbit q) :
    9615 ≤ Q := by
  obtain ⟨L, i, j, k, p, q, r, -, -, -, hk, hp, hq, hr, hpq, hqr, hpr,
    hpQ, hqQ, hrQ, -, -, hrk⟩ := h
  have hd : p * q * r ∣ Q := by
    have h₁ := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpQ hqQ
    exact (((Nat.coprime_primes hp hr).mpr hpr).mul_left
      ((Nat.coprime_primes hq hr).mpr hqr)).mul_dvd_of_dvd_of_dvd h₁ hrQ
  have hodd : ¬ 2 ∣ Q := by obtain ⟨m, hm⟩ := ho; omega
  have h₁ : 15 ≤ p * q := by
    have hp₃ := hp.two_le
    have hq₃ := hq.two_le
    have hp₂ : ¬ 2 ∣ p := fun h ↦ hodd (h.trans hpQ)
    have hq₂ : ¬ 2 ∣ q := fun h ↦ hodd (h.trans hqQ)
    rcases (show 5 ≤ p ∨ 5 ≤ q by omega) with h | h
    · exact Nat.mul_le_mul h (by omega : 3 ≤ q)
    · exact Nat.mul_le_mul (by omega : 3 ≤ p) h
  by_contra! hlt
  have h₂ : r < 641 := by
    by_contra! h
    exact hlt.not_ge ((Nat.mul_le_mul h₁ h).trans (Nat.le_of_dvd ho.pos hd))
  have hrs := small_prime hr (fun e ↦ hodd (e ▸ hrQ)) h₂ hk hrk
  obtain ⟨R, he⟩ := hrQ
  have hor : Odd R := by
    apply Nat.not_even_iff_odd.mp
    intro h
    exact hodd (he.symm ▸ dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) _)
  have hR : R < 50 := by rcases hrs with h | h <;> rw [h] at he <;> omega
  obtain ⟨n, hn, h₁₉₃, h₄₄₉⟩ := cofactor_period hor hR
  have h' := hf r R n he hn
  have hd' : r ∣ Q := he.symm ▸ dvd_mul_right _ _
  rcases hrs with rfl | rfl
  · exact h₁₉₃ (hd'.trans (h'.resolve_right not_signedOrbit_193))
  · exact h₄₄₉ (hd'.trans (h'.resolve_right not_signedOrbit_449))

end RokickiConstant.CrossBase.Orbit

#print axioms RokickiConstant.CrossBase.Orbit.lower_bound
