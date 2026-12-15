/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLocalCarry

/-! # Periodic corrections suffice for a rational intercept -/

namespace RokickiConstant.CrossBase.Sync

variable {d : ℕ → ℕ} {s : ℤ} {N L : ℕ}

private theorem residual_period (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1)
    (hp : ∀ i ≥ N, correction d s (i + L) = correction d s i) :
    residual d s (N + L) = residual d s N := by
  let f (i : ℕ) := residual d s (i + L) - residual d s i
  have h (j : ℕ) : f (N + j) = 4 ^ j * f N := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, pow_succ', mul_assoc, ← ih]
      dsimp [f]
      rw [show N + j + 1 + L = N + j + L + 1 by omega, residual_step hd hs,
        residual_step hd hs, hp _ (by omega)]
      ring
  by_contra he
  have hne : 0 < |f N| := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (8 / |f N|) (by norm_num : (1 : ℝ) < 4)
  have h₀ : |f (N + j)| ≤ 8 := by
    dsimp [f]
    apply (abs_sub _ _).trans
    linarith [residual_bound hd hs (N + j + L), residual_bound hd hs (N + j)]
  rw [h j, abs_mul, abs_of_pos (by positivity : 0 < (4 : ℝ) ^ j)] at h₀
  exact (not_lt.mpr h₀) ((div_lt_iff₀ hne).mp hj)

private theorem residual_integer (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1) (i : ℕ) :
    ∃ z : ℤ, residual d s i =
      4 ^ i * (3 * binaryTail d 0 - s * expansionTail 4 d 0) + z := by
  induction i with
  | zero => exact ⟨-state d 0, by simp [residual, sub_eq_add_neg]⟩
  | succ i ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨4 * z + s * correction d s i, ?_⟩
    rw [residual_step hd hs, hz, pow_succ']
    push_cast
    ring

/-- Even eventual periodicity without a binary alphabet suffices in this direction.
A preperiod N and period L give the explicit denominator 4^N (4^L - 1). -/
theorem periodic_correction (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1)
    (hL : 0 < L) (hp : ∀ i ≥ N, correction d s (i + L) = correction d s i) :
    ∃ A : ℤ, 3 * binaryTail d 0 - s * expansionTail 4 d 0 = A / (4 ^ N * (4 ^ L - 1)) := by
  have he := residual_period hd hs hp
  obtain ⟨u, hu⟩ := residual_integer hd hs N
  obtain ⟨v, hv⟩ := residual_integer hd hs (N + L)
  have hpos : 0 < (4 : ℝ) ^ L - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hL.ne')
  refine ⟨u - v, (eq_div_iff (by positivity)).mpr ?_⟩
  rw [pow_add] at hv
  push_cast
  linear_combination he + hu - hv

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.periodic_correction
