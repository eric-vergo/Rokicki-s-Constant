/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOpposite

/-! # Reflection of a predecessor relative to the common fixed reading -/

namespace RokickiConstant.CrossBase.CoprimeGrid

variable {N t : ℕ} {r : ℚ} {s : ℤ}

private theorem double_grid
    (hg : ∃ A : ℤ, (2 : ℝ) ^ t * (3 * (4 ^ N + 1)) * r = A) :
    ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * (2 * N)) - 1) * r = A := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨m, hm⟩ := sub_one_dvd_pow_sub_one (4 : ℤ) N
  have h : (4 : ℝ) ^ N - 1 = 3 * m := by exact_mod_cast hm
  refine ⟨a * m, ?_⟩
  rw [pow_mul, show 2 * N = N * 2 by omega, pow_mul, Int.cast_mul]
  norm_num
  linear_combination (m : ℝ) * ha + 2 ^ t * (4 ^ N + 1) * (r : ℝ) * h

private theorem phase_grid {D : ℕ} {c : ℝ} (hD : 0 < D)
    (hg : ∃ A : ℤ, (2 : ℝ) ^ t * (3 * (4 ^ N + 1)) * r = A)
    (hc : ∀ i : ℕ, D ∣ i → D ≤ i → IntCongr (2 ^ i * r) c) :
    ∃ a : ℤ, 3 * (4 ^ N + 1) * c = a := by
  let i := D * (t + 1)
  have h₁ : t ≤ i := by dsimp [i]; nlinarith
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hc i (dvd_mul_right _ _) (by dsimp [i]; nlinarith)
  refine ⟨2 ^ (i - t) * a - 3 * (4 ^ N + 1) * b, ?_⟩
  push_cast
  have hf : (2 : ℝ) ^ (i - t) * 2 ^ t = 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel h₁]
  linear_combination 2 ^ (i - t) * ha - 3 * (4 ^ N + 1) * hb - 3 * (4 ^ N + 1) * (r : ℝ) * hf

private theorem reflected {x : ℕ → ℕ → ℕ} {c : ℝ}
    (hN : 0 < N) (hs : s = 1 ∨ s = -1) (h : Path (2 * N) s c x) (hx : ∀ j, x 0 j = 0)
    (hg : ∃ a : ℤ, 3 * (4 ^ N + 1) * c = a) : ∃ a : ℤ, 15 * c = a := by
  obtain ⟨v, g⟩ := h.fixed hs (by omega)
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := h.edge 0
  rw [show binaryTail (x 0) 0 = 0 by simp [binaryTail, hx]] at hb
  have hy : ∃ z : ℤ, 3 * (4 ^ N + 1) * expansionTail 4 (x 1) 0 = z := by
    refine ⟨-s * (a + 3 * (4 ^ N + 1) * b), ?_⟩
    rcases hs with rfl | rfl <;> push_cast at * <;> norm_num at * <;>
      linarith [congrArg (fun y : ℝ ↦ 3 * (4 ^ N + 1) * y) hb]
  have hp := (g.compress_pair h hs 1 N (by simp)).1
  have he : v = x 1 := eq_of_opposite (h.digit 1) (g.digit 0) (h.interior 0) hy hp
  obtain ⟨m, hm⟩ := g.edge 0
  change 3 * binaryTail v 0 - (c + s * expansionTail 4 v 0) = m at hm
  rw [he] at hm
  obtain ⟨z, hz⟩ := (alternating_of_third (h.digit 1) (h.interior 0)
    (n := m - b) (by push_cast; linarith)).2
  refine ⟨-15 * b - s * z, ?_⟩
  push_cast
  linear_combination -15 * hb - (s : ℝ) * hz

set_option maxHeartbeats 500000 in
-- Specializing the predecessor grids involves two different rational clearances.
/-- No upper bound on the order of four is needed when a power acts
as negation after removing a factor of three. -/
theorem oppositeRestriction_proof : oppositeRestriction := by
  intro d N t r hN hd h₀ h₁ hgrid hrel
  have hgrid' := double_grid hgrid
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
  obtain ⟨a, ha⟩ := reflected hN hs h hx (phase_grid hD hgrid hc)
  exact lift_fifteenths hgrid' hdvd hc ha

end RokickiConstant.CrossBase.CoprimeGrid

#print axioms RokickiConstant.CrossBase.CoprimeGrid.oppositeRestriction_proof
