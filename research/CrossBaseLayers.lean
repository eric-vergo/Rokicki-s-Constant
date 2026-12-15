/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLayerTargets

/-! # Extracting three distinct prime factors from period restrictions -/

namespace RokickiConstant.CrossBase.Layers

variable {Q i j L B : ℕ}

/-- The period grid through the given layer. -/
def grid (L i : ℕ) := 4 ^ (2 ^ i * L) - 1

theorem grid_succ (L i : ℕ) : grid L (i + 1) = grid L i * layer L (i + 1) := by
  unfold grid
  rw [layer, pow_succ, mul_right_comm (2 ^ i) 2 L, pow_mul]
  have h : 1 ≤ 4 ^ (2 ^ i * L) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one, pow_two]
  omega

theorem grid_dvd (h : i ≤ j) : grid L i ∣ grid L j :=
  Nat.pow_sub_one_dvd_pow_sub_one 4 (mul_dvd_mul (pow_dvd_pow 2 h) (dvd_refl L))

theorem layer_dvd (L i : ℕ) : layer L i ∣ grid L i := by
  cases i with
  | zero => simp [grid, layer]
  | succ i => rw [grid_succ]; exact dvd_mul_left _ _

private theorem extract {n : ℕ} (hd : Q ∣ grid L n * B) (hb : ¬ Q ∣ B) :
    ∃ i p, i ≤ n ∧ Nat.Prime p ∧ p ∣ Q ∧ p ∣ layer L i ∧ Q ∣ grid L i * B := by
  induction n with
  | zero =>
    have h : ¬ Q.Coprime (layer L 0) := by
      intro hc
      exact hb (hc.dvd_of_dvd_mul_left (by simpa [layer, grid] using hd))
    obtain ⟨p, hp, hq, hl⟩ : ∃ p, Nat.Prime p ∧ p ∣ Q ∧ p ∣ layer L 0 := by
      by_contra! h'
      exact h (Nat.coprime_of_dvd h')
    exact ⟨0, p, le_rfl, hp, hq, hl, hd⟩
  | succ n ih =>
    by_cases h : Q ∣ grid L n * B
    · obtain ⟨i, p, hi, hp, hq, hl, h'⟩ := ih h
      exact ⟨i, p, by omega, hp, hq, hl, h'⟩
    have hc : ¬ Q.Coprime (layer L (n + 1)) := by
      intro hc
      rw [grid_succ, mul_comm (grid L n), mul_assoc] at hd
      exact h (hc.dvd_of_dvd_mul_left hd)
    obtain ⟨p, hp, hq, hl⟩ : ∃ p, Nat.Prime p ∧ p ∣ Q ∧ p ∣ layer L (n + 1) := by
      by_contra! h'
      exact hc (Nat.coprime_of_dvd h')
    exact ⟨n + 1, p, le_rfl, hp, hq, hl, hd⟩

theorem distinct (ho : Odd Q) (h : i < j) {p q : ℕ}
    (hp : p.Prime) (hd : p ∣ Q) (hi : p ∣ layer L i) (hj : q ∣ layer L j) : p ≠ q := by
  rintro rfl
  cases j with
  | zero => omega
  | succ j =>
    have h₁ := hi.trans ((layer_dvd L i).trans (grid_dvd (by omega : i ≤ j)))
    have h₂ := Nat.dvd_sub hj h₁
    have h₃ : 1 ≤ 4 ^ (2 ^ j * L) := Nat.one_le_pow _ _ (by decide)
    rw [layer, grid, show 4 ^ (2 ^ j * L) + 1 - (4 ^ (2 ^ j * L) - 1) = 2 by omega] at h₂
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
    obtain ⟨k, hk⟩ := ho
    rw [he] at hd
    omega

/-- All odd prime powers, including common factors of numerator and
denominator, are handled by successively retaining only necessary layers. -/
theorem three (ho : Odd Q)
    (he : ∀ L, Odd L → ¬ Q ∣ 4 ^ (8 * L) - 1)
    (hp : ∀ L i j, Odd L → i < j → ¬ Q ∣ layer L i * layer L j) :
    threeLayers Q := by
  have hc : Nat.Coprime 4 Q := (Nat.coprime_two_left.mpr ho).pow_left 2
  obtain ⟨a, L, hL, ha⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.totient_pos.mpr ho.pos).ne'
  have hd : Q ∣ grid L a * 1 := by
    rw [mul_one, grid, ← ha]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp (Nat.ModEq.pow_totient hc).symm
  have he' : ¬ Q ∣ grid L 3 := he L hL
  obtain ⟨k, r, -, hr, hrQ, hrk, hk⟩ := extract hd
    (fun h ↦ he' (h.trans (one_dvd _)))
  rw [mul_one] at hk
  have h₄ : 4 ≤ k := by
    by_contra! h
    exact he' (hk.trans (grid_dvd (by omega : k ≤ 3)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [grid_succ] at hk
  obtain ⟨j, q, hj, hq, hqQ, hqj, hj'⟩ := extract hk
    (fun h ↦ hp L 0 (k + 1) hL (by omega) (h.trans (dvd_mul_left _ _)))
  have hj₀ : j ≠ 0 := by
    rintro rfl
    exact hp L 0 (k + 1) hL (by omega) (by simpa [grid, layer] using hj')
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
  rw [grid_succ, mul_assoc] at hj'
  obtain ⟨i, p, hi, hp', hpQ, hpi, -⟩ := extract hj' (hp L (j + 1) (k + 1) hL (by omega))
  exact ⟨L, i, j + 1, k + 1, p, q, r, hL, by omega, by omega, h₄, hp', hq, hr,
    distinct ho (by omega) hp' hpQ hpi hqj, distinct ho (by omega) hq hqQ hqj hrk,
    distinct ho (by omega) hp' hpQ hpi hrk, hpQ, hqQ, hrQ, hpi, hqj, hrk⟩

end RokickiConstant.CrossBase.Layers

#print axioms RokickiConstant.CrossBase.Layers.three
