/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitMomentScalar
import research.DigitMomentMixed
import Mathlib.Algebra.Order.Chebyshev

/-! # Controlling lower products by the gap between two higher moments -/

open Filter Topology Finset
namespace RokickiConstant.Angular.Raw

private theorem local_bounds {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 2) (R M n : ℕ) :
    localAvg a R M n ∈ Set.Icc (0:ℝ) 2 := by
  unfold localAvg
  refine ⟨div_nonneg (sum_nonneg fun _ _ ↦ (ha _).1) (by positivity),?_⟩
  by_cases hm : M = 0
  · simp [hm]
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mpr
  exact (sum_le_sum fun _ _ ↦ (ha _).2).trans_eq (by simp [mul_comm])

private theorem mean_gap {N : ℕ} (hn : 0 < N) (a : ℕ → ℝ) (R M m l : ℕ) :
    avg (fun n ↦ gap m l (localAvg a R M n)) N =
      m*(mixed a ∅ R l M N-1) - l*(mixed a ∅ R m M N-1) := by
  simp only [avg,gap,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    mixed,anchor,prod_empty,one_mul]
  have hp : 0 < (N:ℝ) := by positivity
  field_simp

private theorem avg_sq_le (f : ℕ → ℝ) {N : ℕ} (hn : 0 < N) :
    avg f N ^ 2 ≤ avg (fun n ↦ f n ^ 2) N := by
  have hp : 0 < (N:ℝ) := by positivity
  have hh := sq_sum_le_card_mul_sum_sq (s := range N) (f := f)
  rw [card_range] at hh
  unfold avg
  field_simp
  linarith only [hh]

theorem mixed_variance {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 2)
    {m l : ℕ} (hm : 0 < m) (hl : m < l) (J : Finset ℕ) (R k M : ℕ)
    {N : ℕ} (hn : 0 < N) :
    (mixed a J R k M N - avg (anchor a J) N)^2 ≤
      ((2:ℝ)^J.card * 2^k)^2 * (m*(mixed a ∅ R l M N-1) - l*(mixed a ∅ R m M N-1)) := by
  let f := fun n ↦ anchor a J n * localAvg a R M n ^ k - anchor a J n
  have he : mixed a J R k M N - avg (anchor a J) N = avg f N := by
    simp [mixed,avg,f,sum_sub_distrib,sub_div]
  rw [he,← mean_gap hn]
  apply le_trans (avg_sq_le f hn)
  unfold avg
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro n _
  have h := local_bounds ha R M n
  have hb := anchor_bounds ha J n
  have h₁ : |f n| ≤ (2^J.card * 2^k) * |localAvg a R M n - 1| := by
    unfold f
    rw [← mul_sub_one,abs_mul,abs_of_nonneg hb.1,mul_assoc]
    exact mul_le_mul hb.2 (power_error h k) (abs_nonneg _) (by positivity)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs,mul_pow,sq_abs] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left (variance_le_gap hm hl h.1) (sq_nonneg _))

end RokickiConstant.Angular.Raw

#print axioms RokickiConstant.Angular.Raw.mixed_variance
