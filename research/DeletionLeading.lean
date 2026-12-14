/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionConjugate

/-! # A nonzero limiting leading coefficient prevents unbounded roots -/

open Filter Topology Polynomial Finset
namespace RokickiConstant.SparseDeletion

theorem leading_limit {d : ℕ} {c : ℕ → ℕ → ℂ} {v : ℕ → ℂ}
    {x w : ℕ → ℂ} {z : ℂ} (hc : ∀ i, Tendsto (fun n ↦ c n i) atTop (𝓝 (v i)))
    (hx : Tendsto (fun n ↦ w n * x n) atTop (𝓝 z))
    (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n ↦ w n ^ d * ∑ i ∈ range (d+1), c n i * x n ^ i) atTop
      (𝓝 (v d * z ^ d)) := by
  have ht := tendsto_finsetSum (range (d+1))
    (fun i _ ↦ ((hc i).mul (hx.pow i)).mul (hw.pow (d-i)))
  have he : (∑ i ∈ range (d+1), v i * z ^ i * (0 : ℂ) ^ (d-i)) = v d * z ^ d := by
    rw [sum_eq_single_of_mem d (by simp)]
    · simp
    intro i hi hi'
    have := mem_range.mp hi
    rw [zero_pow (by omega : d-i ≠ 0), mul_zero]
  rw [he] at ht
  refine ht.congr fun n ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have h : i + (d-i) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [mul_pow]
  conv_rhs => lhs; rw [← h, pow_add]
  ring

theorem unbounded_roots {d : ℕ} {c : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    {x : ℕ → ℝ} {a : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hc : ∀ i, Tendsto (fun n ↦ c n i) atTop (𝓝 (v i))) (hd : v d ≠ 0)
    (hx : Tendsto x atTop (𝓝 a)) :
    ∀ᶠ n in atTop, (∑ i ∈ range (d+1), (c n i : ℂ) * ((x n : ℂ) + 2^(n+1) * z) ^ i) ≠ 0 := by
  let w := fun n : ℕ ↦ ((2 : ℂ)⁻¹) ^ (n+1)
  have hw : Tendsto w atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(2 : ℂ)⁻¹‖ < 1 by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun n ↦ w n * ((x n : ℂ) + 2^(n+1) * z)) atTop (𝓝 z) := by
    have ht := (hw.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hx)).add_const z
    rw [zero_mul, zero_add] at ht
    refine ht.congr fun n ↦ ?_
    simp only [Function.comp_apply, w, inv_pow, mul_add]
    field_simp
  have hl := leading_limit (d := d) (c := fun n i ↦ (c n i : ℂ)) (v := fun i ↦ (v i : ℂ))
    (fun i ↦ Complex.continuous_ofReal.continuousAt.tendsto.comp (hc i)) hu hw
  exact (hl.eventually_ne (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd)
    (pow_ne_zero d hz))).mono fun _ h ↦ right_ne_zero_of_mul h

end RokickiConstant.SparseDeletion
