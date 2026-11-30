/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCoefficientSeries

/-! # Exact convergence disk of the unbounded prime generating series -/

open Filter Topology
namespace RokickiConstant.PrimeCoefficient

/-- The complex series converges exactly at the points of the open unit disk. -/
theorem summable_iff (z : ℂ) :
    Summable (fun n : ℕ ↦ (oddPrime n : ℂ) * z ^ n) ↔ ‖z‖ < 1 := by
  constructor
  · intro hs
    by_contra! hz
    obtain ⟨n,hn⟩ := (hs.tendsto_atTop_zero.norm.eventually
      (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))).exists
    simp only [norm_mul, norm_pow, Complex.norm_natCast] at hn
    exact hn.not_ge (one_le_mul_of_one_le_of_one_le (by exact_mod_cast oddPrime_pos n)
      (one_le_pow₀ hz))
  · intro hz
    let g (k n : ℕ) := (n : ℝ) ^ k * ‖z‖^n
    have hg (k : ℕ) : Summable (g k) :=
      summable_pow_mul_geometric_of_norm_lt_one k (by simpa using hz)
    apply Summable.of_norm_bounded (((hg 2).mul_left 16).add
      (((hg 1).mul_left 128).add ((hg 0).mul_left 256)))
    intro n
    simp only [norm_mul, norm_pow, Complex.norm_natCast, g, pow_one, pow_zero, one_mul]
    have h := mul_le_mul_of_nonneg_right (ErdosPrimeSeries.oddPrime_le_sq n)
      (pow_nonneg (norm_nonneg z) n)
    linarith

end RokickiConstant.PrimeCoefficient
