/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseColumnStart

/-! # One negating scale with an arbitrary odd-order factor -/

namespace RokickiConstant.CrossBase.CoprimeGrid

variable {N L t : ℕ} {r : ℚ}

private theorem column_grid (hd : L ∣ N)
    (hg : ∃ A : ℤ, (2 : ℝ) ^ t * ((4 ^ N + 1) * (4 ^ L - 1)) * r = A) :
    ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * (2 * N)) - 1) * r = A := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨k, hk⟩ := hd
  obtain ⟨m, hm⟩ := sub_one_dvd_pow_sub_one ((4 : ℤ) ^ L) k
  rw [← pow_mul, ← hk] at hm
  have h : (4 : ℝ) ^ N - 1 = (4 ^ L - 1) * m := by exact_mod_cast hm
  refine ⟨a * m, ?_⟩
  rw [pow_mul, show 2 * N = N * 2 by omega, pow_mul]
  push_cast
  norm_num
  linear_combination (m : ℝ) * ha + 2 ^ t * (4 ^ N + 1) * (r : ℝ) * h

private theorem column_phase {D : ℕ} {c : ℝ} (hD : 0 < D)
    (hg : ∃ A : ℤ, (2 : ℝ) ^ t * ((4 ^ N + 1) * (4 ^ L - 1)) * r = A)
    (hc : ∀ i : ℕ, D ∣ i → D ≤ i → IntCongr (2 ^ i * r) c) :
    ∃ a : ℤ, ((4 ^ N + 1) * (4 ^ L - 1)) * c = a := by
  let i := D * (t + 1)
  have h₁ : t ≤ i := by dsimp [i]; nlinarith
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hc i (dvd_mul_right _ _) (by dsimp [i]; nlinarith)
  refine ⟨2 ^ (i - t) * a - ((4 ^ N + 1) * (4 ^ L - 1)) * b, ?_⟩
  push_cast
  have hf : (2 : ℝ) ^ (i - t) * 2 ^ t = 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel h₁]
  linear_combination 2 ^ (i - t) * ha - ((4 ^ N + 1) * (4 ^ L - 1)) * hb -
    ((4 ^ N + 1) * (4 ^ L - 1)) * (r : ℝ) * hf

set_option maxHeartbeats 500000 in
/-- No bound is required on either the odd or the two-power part of
the period when the positive two-adic order occurs on just one scale. -/
theorem columnRestriction_proof : columnRestriction := by
  intro d a L t r hL hd h₀ h₁ hgrid hrel
  let N := 2 ^ a * L
  have hN : 0 < N := by have := hL.pos; dsimp [N]; positivity
  have hgrid' := column_grid (dvd_mul_left L (2 ^ a)) hgrid
  obtain ⟨D, hD, hdvd, c, hg, hc⟩ := fixed_phase (by omega : 0 < 2 * (2 * N)) hgrid'
  obtain ⟨s, hs, hr⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (↑(3 : ℕ) : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ 2) d 0 := by
    rcases hrel with h | h
    · exact ⟨-1, .inr rfl, by norm_num; linarith⟩
    · exact ⟨1, .inl rfl, by norm_num; linarith⟩
  have hz : 0 ∈ State d D (2 * N) := ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩,
    bilateral_zero_of_digit_runs hd h₀ h₁ hD D⟩
  obtain ⟨x, h, hx⟩ := path_of_predecessors hz (s := s) (c := c) (by
    intro a ha
    obtain ⟨a', ha', hi', he'⟩ := predecessor_in_grid hd (binaryTail_mem_Ioo_of_runs hd h₀ h₁)
      (by decide : 2 ≤ 2) (by decide : 0 < 3) (by omega : 0 < 2 * N)
      ((dvd_mul_left _ _).trans hdvd) hs hr hg hc ha
    exact ⟨a', ha', hi', he'⟩)
  obtain ⟨a, ha⟩ := Column.first h hx hs hL (column_phase hD hgrid hc)
  exact lift_fifteenths hgrid' hdvd hc ha

end RokickiConstant.CrossBase.CoprimeGrid

#print axioms RokickiConstant.CrossBase.CoprimeGrid.columnRestriction_proof
