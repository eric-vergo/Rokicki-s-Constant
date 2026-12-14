/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MarkedMomentTargets

/-! # Finite translation and the alternating inversion identity -/

open Finset

namespace RokickiConstant.MarkedMoments

private noncomputable def trunc (n r : ℕ) (x h : ℝ) :=
  ∑ i ∈ range r, (-h) ^ i * n.choose i * x ^ (n - i)

private theorem trunc_succ (n r : ℕ) (x h : ℝ) :
    trunc (n + 1) (r + 1) x h = x * trunc n (r + 1) x h - h * trunc n r x h := by
  unfold trunc
  rw [sum_range_succ', sum_range_succ' (fun i ↦ (-h) ^ i * n.choose i * x ^ (n - i))]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  rw [mul_add, pow_succ' x, add_sub_right_comm, mul_sum, mul_sum, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, pow_succ' (-h)]
  by_cases hi : i + 1 ≤ n
  · rw [show n - i = n - (i + 1) + 1 by omega, pow_succ x]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < i + 1)]
    push_cast
    ring

private theorem trunc_error (n r : ℕ) {x h : ℝ} (hh : 0 ≤ h) (hx : h ≤ x) (hu : x ≤ 1) :
    |(x - h) ^ n - trunc n r x h| ≤ h ^ r * n.choose r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [trunc]
    | succ r =>
      unfold trunc
      rw [sum_range_succ']
      simp
  | succ n ih =>
    cases r with
    | zero =>
      simp only [trunc, range_zero, sum_empty, sub_zero, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx) _)]
      exact pow_le_one₀ (sub_nonneg.mpr hx) (by linarith)
    | succ r =>
      rw [trunc_succ, pow_succ' (x - h), show
        (x - h) * (x - h) ^ n - (x * trunc n (r + 1) x h - h * trunc n r x h) =
        x * ((x - h) ^ n - trunc n (r + 1) x h) - h * ((x - h) ^ n - trunc n r x h) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hh.trans hx), abs_of_nonneg hh,
        Nat.choose_succ_succ, Nat.cast_add, mul_add, add_comm (h ^ _ * _)]
      refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hu).trans (ih _)) ?_
      exact (mul_le_mul_of_nonneg_left (ih r) hh).trans_eq (by ring)

theorem moment_translation (B : ℕ) (a : ℕ → ℝ) {x h : ℝ} (hh : 0 ≤ h)
    (hx : h ≤ x) (hu : x ≤ 1) (k r : ℕ) :
    |moment B a (x - h) k -
      ∑ i ∈ range r, (-h) ^ i * (k + i).choose k * moment B a x (k + i)| ≤
      h ^ r * (k + r).choose k * moment B (fun d ↦ |a d|) 1 (k + r) := by
  unfold moment
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d _
  have hc (i : ℕ) : (d.choose (k + i) : ℝ) * (k + i).choose k =
      d.choose k * ((d - k).choose i : ℝ) := by
    exact_mod_cast (by simpa using Nat.choose_mul (n := d) (Nat.le_add_right k i))
  have he : (∑ i ∈ range r, (-h) ^ i * ((k + i).choose k : ℝ) *
      (a d * d.choose (k + i) * x ^ (d - (k + i)))) =
      a d * d.choose k * trunc (d - k) r x h := by
    unfold trunc
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← Nat.sub_sub]
    linear_combination (-h) ^ i * a d * x ^ (d - k - i) * hc i
  rw [he, ← mul_sub, abs_mul, abs_mul, Nat.abs_cast, one_pow, mul_one]
  refine (mul_le_mul_of_nonneg_left (trunc_error _ _ hh hx hu) (by positivity)).trans_eq ?_
  linear_combination -h ^ r * |a d| * hc r

theorem moment_zero (B : ℕ) (a : ℕ → ℝ) (hb : 0 < B) : moment B a 0 0 = a 0 := by
  unfold moment
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hb)]
  · simp
  · intro d _ hd
    simp [zero_pow hd]

theorem finiteInversion_proof : finiteInversion := by
  intro B a hb
  refine ⟨?_, fun _ _ hh hx hu ↦ moment_translation B a hh hx hu⟩
  have h := moment_translation B a (by norm_num : (0 : ℝ) ≤ 1) le_rfl le_rfl 0 B
  have he : moment B (fun d ↦ |a d|) 1 B = 0 := by
    apply sum_eq_zero
    intro d hd
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hd)]
  simp [he, moment_zero B a hb, sub_eq_zero] at h
  exact h

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.finiteInversion_proof
