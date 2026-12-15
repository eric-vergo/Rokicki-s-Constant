/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOrbitTargets
import research.CrossBaseCoprimeGrid

/-! # Reduced denominator of a sparse predecessor -/

namespace RokickiConstant.CrossBase.Orbit

open CoprimeGrid

variable {d : ℕ → ℕ} {Q t : ℕ} {A : ℤ} {r : ℚ}

/-- The phase multiplication only introduces powers of two, so the
reduced odd denominator survives at the first sparse predecessor. -/
theorem primitive (hd : ∀ j, d j ≤ 1)
    (h₀ : ∀ K, ∃ n, ∀ j < K, d (n + j) = 0) (h₁ : ∀ K, ∃ n, ∀ j < K, d (n + j) = 1)
    (ho : Odd Q) (ha : Q.Coprime A.natAbs)
    (hr : (r : ℝ) = A / (2 ^ t * Q))
    (hrel : 3 * binaryTail d 0 + expansionTail 4 d 0 = r ∨
      3 * binaryTail d 0 - expansionTail 4 d 0 = r) :
    ∃ (w : ℕ → ℕ) (a : ℤ), (∀ i, w i ≤ 1) ∧
      IsCoprime (Q : ℤ) a ∧ Q * expansionTail 4 w 0 = a := by
  let L := Q.totient
  have hL : 0 < L := Nat.totient_pos.mpr ho.pos
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast ho.pos.ne'
  have hdvd : Q ∣ 2 ^ (2 * L) - 1 := by
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left L 2))
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)).symm
  obtain ⟨k, hk⟩ := hdvd
  have hg : ∃ z : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * L) - 1) * r = z := by
    have hpos : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
    have h : (2 : ℝ) ^ (2 * L) - 1 = Q * k := by exact_mod_cast hk
    refine ⟨A * k, ?_⟩
    rw [hr, h]
    push_cast
    field_simp
  obtain ⟨D, hD, hd', c, hc, hh⟩ := fixed_phase (by omega : 0 < 2 * L) hg
  obtain ⟨s, hs, he⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (↑(3 : ℕ) : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ 2) d 0 := by
    rcases hrel with h | h
    · exact ⟨-1, .inr rfl, by norm_num; linarith⟩
    · exact ⟨1, .inl rfl, by norm_num; linarith⟩
  have hz : 0 ∈ State d D L := ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩,
    bilateral_zero_of_digit_runs hd h₀ h₁ hD D⟩
  obtain ⟨_, -, -, w, hw, -, -, b, hb⟩ := predecessor_in_grid hd
    (binaryTail_mem_Ioo_of_runs hd h₀ h₁) (by decide : 2 ≤ 2) (by decide : 0 < 3)
    hL ((dvd_mul_left _ _).trans hd') hs he hc hh hz
  let i := D * (t + 1)
  have hti : t ≤ i := by dsimp [i]; nlinarith
  obtain ⟨e, hec⟩ := hh i (dvd_mul_right _ _) (by dsimp [i]; nlinarith)
  have hf : (2 : ℝ) ^ i * r * Q = 2 ^ (i - t) * A := by
    rw [hr, show i = i - t + t from (Nat.sub_add_cancel hti).symm]
    rw [Nat.add_sub_cancel, pow_add]
    field_simp
  let z : ℤ := 2 ^ (i - t) * A + Q * (b - e)
  have hcop : IsCoprime (Q : ℤ) z := by
    have h₂ : IsCoprime (Q : ℤ) ((2 : ℤ) ^ (i - t)) := by
      exact_mod_cast ((Nat.coprime_two_left.mpr ho).symm.pow_right (i - t)).isCoprime
    have hA : IsCoprime (Q : ℤ) A := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
      exact ha
    exact (h₂.mul_right hA).add_mul_left_right _
  rcases hs with rfl | rfl
  · refine ⟨w, -z, hw, hcop.neg_right, ?_⟩
    dsimp only [z]
    norm_num at hb
    push_cast
    linear_combination -(Q : ℝ) * hb + (Q : ℝ) * hec - hf
  · refine ⟨w, z, hw, hcop, ?_⟩
    dsimp only [z]
    norm_num at hb
    push_cast
    linear_combination (Q : ℝ) * hb - (Q : ℝ) * hec + hf

end RokickiConstant.CrossBase.Orbit

#print axioms RokickiConstant.CrossBase.Orbit.primitive
