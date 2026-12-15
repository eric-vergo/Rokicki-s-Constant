/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLocalCarry
import research.CrossBaseOrbitFactor

/-! # The periodic sparse predecessor determines every late correction bit -/

namespace RokickiConstant.CrossBase.Sync

open CoprimeGrid

variable {d w : ℕ → ℕ} {s : ℤ} {L t D : ℕ} {r : ℚ} {c : ℝ}

/-- The sparse phase determined at a multiple of the period can be
transported to every index after the dyadic denominator clears. -/
private theorem phase_transfer (hD : 2 * L ∣ D)
    (hg : ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * L) - 1) * r = A)
    (hc : IntCongr (2 ^ D * r) c) (i : ℕ) (hi : t ≤ 2 * i) :
    IntCongr (2 ^ (2 * i) * r) (4 ^ i * c) := by
  obtain ⟨A, hA⟩ := hg
  obtain ⟨k, rfl⟩ := hD
  obtain ⟨z, hz⟩ := hc
  obtain ⟨u, hu⟩ := grid_mul_period
    (show (2 ^ (2 * L) - 1) * ((2 : ℝ) ^ t * r) = A by linarith) k
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi
  refine ⟨4 ^ i * z - 2 ^ m * u, ?_⟩
  push_cast
  rw [show (4 : ℝ) ^ i = 2 ^ (2 * i) by rw [pow_mul]; norm_num, hm, pow_add]
  linear_combination (2 : ℝ) ^ t * 2 ^ m * hz - (2 : ℝ) ^ m * hu

private theorem residual_eq (hd : ∀ i, d i ≤ 1) (hw : ∀ i, w i ≤ 1) (hs : s = 1 ∨ s = -1)
    (hr : (↑(3 : ℕ) : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ 2) d 0)
    (hc : IntCongr 0 (c + s * expansionTail 4 w 0)) (i : ℕ)
    (hi : IntCongr (2 ^ (2 * i) * r) (4 ^ i * c)) :
    residual d s i = -(s : ℝ) * expansionTail 4 w i := by
  obtain ⟨z, hz⟩ := weighted_tail_eq hd (by decide : 2 ≤ 2 ^ 2) hr i
  norm_num at hz
  obtain ⟨b, hb⟩ := hc
  obtain ⟨v, hv⟩ := hi
  obtain ⟨p, hp⟩ := Orbit.shift hw i
  let n := z + v - 4 ^ i * b - s * p
  have h : 3 * binaryTail d (2 * i) - n =
      s * (expansionTail 4 d i - expansionTail 4 w i) := by
    dsimp [n]
    push_cast
    linear_combination hz + hv - (4 : ℝ) ^ i * hb - (s : ℝ) * hp
  have h₀ := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hd i
  have h₁ := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hw i
  norm_num at h₀ h₁
  have hs' : state d i = n := by
    apply state_eq hd
    rw [h, abs_le]
    rcases hs with rfl | rfl <;> push_cast <;> constructor <;>
      linarith [h₀.1, h₀.2, h₁.1, h₁.2]
  rw [residual, hs']
  linarith only [h]

/-- The statement is uniform in the period and has the exact shift threshold. -/
theorem grid (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1)
    (h₀ : ∀ K, ∃ n, ∀ j < K, d (n + j) = 0)
    (h₁ : ∀ K, ∃ n, ∀ j < K, d (n + j) = 1)
    (hr : 3 * binaryTail d 0 - s * expansionTail 4 d 0 = r)
    (hL : 0 < L) (hg : ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * L) - 1) * r = A) :
    ∃ w : ℕ → ℕ, (∀ i, w i ≤ 1) ∧ Function.Periodic w L ∧
      ∀ i, t ≤ 2 * i → correction d s i = w i := by
  obtain ⟨D, hD, hdiv, c, hcg, hc⟩ := fixed_phase (by omega : 0 < 2 * L) hg
  have hz : 0 ∈ State d D L := ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩,
    bilateral_zero_of_digit_runs hd h₀ h₁ hD D⟩
  have he : (↑(3 : ℕ) : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ 2) d 0 := by
    norm_num
    linarith
  obtain ⟨_, -, -, w, hw, hp, -, hh⟩ := predecessor_in_grid hd
    (binaryTail_mem_Ioo_of_runs hd h₀ h₁) (by decide : 2 ≤ 2) (by decide : 0 < 3)
    hL ((dvd_mul_left _ _).trans hdiv) hs he hcg hc hz
  rw [mul_zero] at hh
  have heq (i : ℕ) (hi : t ≤ 2 * i) : residual d s i = -(s : ℝ) * expansionTail 4 w i :=
    residual_eq hd hw hs he hh i (phase_transfer hdiv hg (hc _ (dvd_refl D) le_rfl) i hi)
  refine ⟨w, hw, hp, ?_⟩
  intro i hi
  have h := residual_step hd hs i
  rw [heq _ (by omega), heq _ hi, expansionTail_succ (by decide)
    (fun j ↦ (hw j).trans_lt (by decide : 1 < 4))] at h
  have h' : (correction d s i : ℝ) = w i := by
    rcases hs with rfl | rfl <;> push_cast at h <;> linarith
  exact_mod_cast h'

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.grid
