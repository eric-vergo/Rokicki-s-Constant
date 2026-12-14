/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionIntegralForm

/-! # Small nonzero evaluations at fixed degree force an infinite exponent -/

open Polynomial Filter Topology
namespace RokickiConstant.SparseDeletion

theorem integralForm.vanish {α : ℝ} {e : ℕ → ℕ} {x : ℕ → ℝ}
    (h : integralForm α e x) (hu : ¬ unboundedExponent α)
    (ht : ∀ D : ℕ, Tendsto (fun n ↦ (2 : ℝ) ^ (D * e n) * x n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, x n = 0 := by
  obtain ⟨b, d, M, r, hb, hx⟩ := h
  by_contra he
  have hf : ∃ᶠ n in atTop, x n ≠ 0 := not_eventually.mp he
  apply hu
  refine ⟨r+1, Nat.succ_pos _, fun m N ↦ ?_⟩
  let A := M + (N + 2)
  have hl := (ht (d * (1 + 2*m))).abs.const_mul ((b : ℝ) * ((A : ℝ)*b^2)^m)
  rw [abs_zero, mul_zero] at hl
  obtain ⟨n, hn, ht⟩ := (hf.and_eventually (hl.eventually (gt_mem_nhds zero_lt_one))).exists
  let s := b * 2 ^ (d * e n)
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨P, hp, hc, hv⟩ := hx n
  refine ⟨A * s^2, (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)),
    P, hp.trans (Nat.le_succ _), ?_, ?_, ?_⟩
  · have hm := Nat.mul_le_mul_right (s^2) (Nat.le_add_right M (N+2))
    exact fun i ↦ (hc i).trans (by exact_mod_cast hm)
  · rw [hv]
    exact abs_pos.mpr (mul_ne_zero (by positivity) hn)
  · have ha : 0 < A := by unfold A; omega
    rw [hv, lt_div_iff₀ (by positivity), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    unfold s
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ _) ] at ht
    refine lt_of_eq_of_lt ?_ ht
    push_cast
    rw [show d * (1 + 2*m) * e n = d * e n + d * e n * 2 * m by ring,
      pow_add, pow_mul _ _ m, pow_mul _ _ 2]
    ring

end RokickiConstant.SparseDeletion
