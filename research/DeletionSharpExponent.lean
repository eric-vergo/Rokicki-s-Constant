/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionOrderTargets

/-! # Recovering the sharp degree after clearing denominators -/

open Filter Topology Polynomial
namespace RokickiConstant.SparseDeletion

theorem degree_of_specialization {α : ℝ} (ha : Transcendental ℚ α)
    {P : ℤ[X]} {Q : ℚ[X]} {s : ℕ}
    (he : P.eval₂ (Int.castRingHom ℝ) α = s * aeval α Q) :
    P.natDegree ≤ Q.natDegree := by
  let g := Int.castRingHom ℚ
  have h : P.map g = C (s : ℚ) * Q := by
    apply transcendental_iff_injective.mp ha
    rw [← aeval_eq_aeval_map (φ := g) (by ext; simp [g]) P α, map_mul, aeval_C]
    have hej : aeval α P = (s : ℝ) * aeval α Q := by
      rw [aeval_def, show algebraMap ℤ ℝ = Int.castRingHom ℝ by ext; simp]
      exact he
    simpa using hej
  rw [← natDegree_map_eq_of_injective (show Function.Injective g from Int.cast_injective) P, h]
  exact natDegree_C_mul_le _ _

theorem integralForm.infiniteAt_of_specialization {α : ℝ} {e : ℕ → ℕ} {x : ℕ → ℝ}
    {D : ℕ} (h : integralForm α e x) (ha : Transcendental ℚ α)
    (hf : ∀ᶠ n in atTop, ∃ Q : ℚ[X], Q.natDegree ≤ D ∧ aeval α Q ≠ 0 ∧ aeval α Q = x n)
    (ht : ∀ d : ℕ, Tendsto (fun n ↦ (2 : ℝ) ^ (d * e n) * x n) atTop (𝓝 0)) :
    infiniteAt α D := by
  obtain ⟨b, d, M, r, hb, hx⟩ := h
  intro m N
  let A := M + (N + 2)
  have hl := (ht (d * (1 + 2*m))).abs.const_mul ((b : ℝ) * ((A : ℝ)*b^2)^m)
  rw [abs_zero, mul_zero] at hl
  obtain ⟨n, ⟨Q, hQ, hn, hq⟩, ht⟩ := (hf.and (hl.eventually (gt_mem_nhds zero_lt_one))).exists
  let s := b * 2 ^ (d * e n)
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨P, _, hc, hv⟩ := hx n
  have hp := degree_of_specialization ha (Q := Q) (s := s) (P := P) (by rw [hq]; exact hv)
  refine ⟨A * s^2, (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)),
    P, hp.trans hQ, ?_, ?_, ?_⟩
  · have hm := Nat.mul_le_mul_right (s^2) (Nat.le_add_right M (N+2))
    exact fun i ↦ (hc i).trans (by exact_mod_cast hm)
  · rw [hv, ← hq]
    exact abs_pos.mpr (mul_ne_zero (by positivity) hn)
  · have ha : 0 < A := by unfold A; omega
    rw [hv, lt_div_iff₀ (by positivity), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    unfold s
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ _)] at ht
    refine lt_of_eq_of_lt ?_ ht
    push_cast
    rw [show d * (1 + 2*m) * e n = d * e n + d * e n * 2 * m by ring,
      pow_add, pow_mul _ _ m, pow_mul _ _ 2]
    ring

end RokickiConstant.SparseDeletion
