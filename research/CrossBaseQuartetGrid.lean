/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseQuartetDifference

/-! # The two-scale negation restriction -/

namespace RokickiConstant.CrossBase.CoprimeGrid

variable {N M t : ℕ} {r : ℚ} {s : ℤ}

private theorem quartet_grid (hd : 2 * M ∣ N)
    (hg : ∃ A : ℤ, (2 : ℝ) ^ t * ((4 ^ N + 1) * (4 ^ M + 1)) * r = A) :
    ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * (2 * N)) - 1) * r = A := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨k, hk⟩ := hd
  obtain ⟨m, hm⟩ := sub_one_dvd_pow_sub_one ((4 : ℤ) ^ (2 * M)) k
  have h : (4 : ℝ) ^ N - 1 = (4 ^ M + 1) * (4 ^ M - 1) * m := by
    rw [← pow_mul, ← hk, show 2 * M = M * 2 by omega, pow_mul] at hm
    have h' : (4 : ℝ) ^ N - 1 = ((4 ^ M) ^ 2 - 1) * m := by exact_mod_cast hm
    linear_combination h'
  refine ⟨a * ((4 ^ M - 1) * m), ?_⟩
  rw [pow_mul, show 2 * N = N * 2 by omega, pow_mul]
  push_cast
  norm_num
  linear_combination (4 ^ M - 1) * (m : ℝ) * ha + 2 ^ t * (4 ^ N + 1) * (r : ℝ) * h

private theorem quartet_phase {D : ℕ} {c : ℝ} (hD : 0 < D)
    (hg : ∃ A : ℤ, (2 : ℝ) ^ t * ((4 ^ N + 1) * (4 ^ M + 1)) * r = A)
    (hc : ∀ i : ℕ, D ∣ i → D ≤ i → IntCongr (2 ^ i * r) c) :
    ∃ a : ℤ, ((4 ^ N + 1) * (4 ^ M + 1)) * c = a := by
  let i := D * (t + 1)
  have h₁ : t ≤ i := by dsimp [i]; nlinarith
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hc i (dvd_mul_right _ _) (by dsimp [i]; nlinarith)
  refine ⟨2 ^ (i - t) * a - ((4 ^ N + 1) * (4 ^ M + 1)) * b, ?_⟩
  push_cast
  have hf : (2 : ℝ) ^ (i - t) * 2 ^ t = 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel h₁]
  linear_combination 2 ^ (i - t) * ha - ((4 ^ N + 1) * (4 ^ M + 1)) * hb -
    ((4 ^ N + 1) * (4 ^ M + 1)) * (r : ℝ) * hf

private theorem quartet_path {x : ℕ → ℕ → ℕ} {c : ℝ}
    (hN : 0 < N) (hn : 2 ∣ N) (h₄ : 4 * M ∣ N ∨ Even M)
    (hs : s = 1 ∨ s = -1) (h : Path (2 * N) s c x) (hx : ∀ j, x 0 j = 0)
    (hg : ∃ a : ℤ, ((4 ^ N + 1) * (4 ^ M + 1)) * c = a) : ∃ a : ℤ, 15 * c = a := by
  have g : Path (2 * N) s c (fun i ↦ x (i + 1)) :=
    ⟨fun i ↦ h.digit _, fun i ↦ h.period _, fun i ↦ h.grid _, fun i ↦ h.unit _,
      fun i ↦ h.interior _, fun i ↦ h.edge _⟩
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := h.edge 0
  rw [show binaryTail (x 0) 0 = 0 by simp [binaryTail, hx]] at hb
  have hy : ∃ z : ℤ, ((4 ^ N + 1) * (4 ^ M + 1)) * expansionTail 4 (x 1) 0 = z := by
    refine ⟨-s * (a + ((4 ^ N + 1) * (4 ^ M + 1)) * b), ?_⟩
    rcases hs with rfl | rfl <;> push_cast at * <;> norm_num at * <;>
      linarith [congrArg (fun y : ℝ ↦ ((4 ^ N + 1) * (4 ^ M + 1)) * y) hb]
  have hp := (h.compress_pair g hs 1 N (by simp)).1
  obtain ⟨m, hm⟩ := h.edge 1
  have he : x 1 = x 2 := Quartet.equal (h.digit 1) (h.digit 2) hN h₄ hn hs hp
    ⟨m - b, by push_cast; linarith⟩
    (Quartet.four_digits (h.digit 1) (by omega) (h.period 1) (h.interior 0) hy)
  change 3 * binaryTail (x 1) 0 - (c + s * expansionTail 4 (x 2) 0) = m at hm
  rw [← he] at hm
  obtain ⟨z, hz⟩ := (alternating_of_third (h.digit 1) (h.interior 0)
    (n := m - b) (by push_cast; linarith)).2
  refine ⟨-15 * b - s * z, ?_⟩
  push_cast
  linear_combination -15 * hb - (s : ℝ) * hz

set_option maxHeartbeats 700000 in
-- The two clearing factors are used in the phase grid and the signed quartet.
/-- A product of two negating factors at distinct scales forces fifteenths. -/
theorem quartetRestriction_proof : quartetRestriction := by
  intro d N M t r hN _hM hMN hd h₀ h₁ hgrid hrel
  have hgrid' := quartet_grid hMN hgrid
  by_cases h₄ : 4 * M ∣ N ∨ Even M
  case neg =>
    obtain ⟨k, hk⟩ := hMN
    have ho : Odd M := Nat.not_even_iff_odd.mp (fun h ↦ h₄ (.inr h))
    have hk' : Odd k := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨a, ha⟩
      exact h₄ (.inl ⟨a, by rw [hk, ha]; ring⟩)
    refine oddQuarterPeriodRestriction_proof d (M * k) t r (ho.mul hk') hd h₀ h₁ ?_ hrel
    rw [pow_mul, show 2 * N = 4 * (M * k) by rw [hk]; ring] at hgrid'
    norm_num at hgrid'
    exact hgrid'
  have hn := dvd_trans (dvd_mul_right 2 M) hMN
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
  obtain ⟨a, ha⟩ := quartet_path hN hn h₄ hs h hx (quartet_phase hD hgrid hc)
  exact lift_fifteenths hgrid' hdvd hc ha

end RokickiConstant.CrossBase.CoprimeGrid

#print axioms RokickiConstant.CrossBase.CoprimeGrid.quartetRestriction_proof
