/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionHeight

/-! # Fast convergence forces an exact zero by the integer norm bound -/

open Filter Topology NumberField
namespace RokickiConstant.SparseDeletion

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℝ} {e : ℕ → ℕ}
  {x : ℕ → ℝ}

theorem house_lower (σ : K →+* ℝ) {z : K} (hz : IsIntegral ℤ z) (hn : z ≠ 0) :
    1 ≤ |σ z| * house z ^ (Module.finrank ℚ K - 1) := by
  have hu := norm_norm_le_norm_mul_house_pow z (Complex.ofRealHom.comp σ)
  simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at hu
  refine le_trans ?_ hu
  let a : 𝓞 K := ⟨z, hz⟩
  have ha : a ≠ 0 := fun h ↦ hn (congrArg (fun w : 𝓞 K ↦ (w : K)) h)
  change 1 ≤ ‖Algebra.norm ℚ (a : K)‖
  rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Rat.cast_intCast, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)

theorem controlled.vanish (h : controlled σ e x)
    (ht : ∀ D : ℕ, Tendsto (fun n ↦ (2 : ℝ) ^ (D * e n) * x n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, x n = 0 := by
  obtain ⟨b, d, hb, C, hC, hx⟩ := h
  let r := Module.finrank ℚ K - 1
  have hl := ((ht (d * (1 + 2 * r))).abs.const_mul ((b : ℝ) * (C*b^2)^r))
  rw [abs_zero, mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with n hn
  obtain ⟨z, hz, he, hu⟩ := hx n
  by_contra hne
  have hpos : z ≠ 0 := fun hzero ↦ by
    rw [hzero, map_zero] at he
    exact (mul_ne_zero (by positivity) hne) he.symm
  apply hn.not_ge
  refine (house_lower σ hz hpos).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) hu r)
    (abs_nonneg _)).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ _),
    abs_of_nonneg (Nat.cast_nonneg _)]
  push_cast
  rw [show d * (1 + 2*r) * e n = d * e n + (d * e n) * 2 * r by ring,
    pow_add, pow_mul _ _ r, pow_mul _ _ 2]
  ring

end RokickiConstant.SparseDeletion
