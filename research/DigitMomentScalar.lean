/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitMomentTargets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # A strict gap between two normalized moments -/

namespace RokickiConstant.Angular.Raw

noncomputable def gap (m l : ℕ) (x : ℝ) : ℝ := m*(x^l-1) - l*(x^m-1)

private theorem adjacent_gap {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    (x-1)^2 ≤ gap m (m+1) x := by
  induction m, hm using Nat.le_induction with
  | base =>
    unfold gap
    norm_num
    linarith
  | succ m hm ih =>
    have he : gap (m+1) (m+1+1) x - gap m (m+1) x =
        ((m:ℝ)+1)*x^m*(x-1)^2 := by
      unfold gap
      push_cast
      rw [pow_succ x (m+1),pow_succ x m]
      ring
    exact ih.trans (sub_nonneg.mp (he.symm ▸ (show 0 ≤ ((m:ℝ)+1)*x^m*(x-1)^2 by positivity)))

theorem variance_le_gap {m l : ℕ} (hm : 0 < m) (hl : m < l) {x : ℝ} (hx : 0 ≤ x) :
    (x-1)^2 ≤ gap m l x := by
  induction l, hl using Nat.le_induction with
  | base => exact adjacent_gap hm hx
  | succ l h ih =>
    have he : l * gap m (l+1) x = (l+1:ℝ) * gap m l x + m * gap l (l+1) x := by
      unfold gap
      push_cast
      ring
    have hp : 0 < l := by omega
    have hn := (sq_nonneg _).trans (adjacent_gap hp hx)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (l:ℝ))
    rw [he]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hn,
      mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) l), (sq_nonneg _).trans ih]

theorem power_error {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 2) (k : ℕ) :
    |x^k-1| ≤ (2:ℝ)^k * |x-1| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show x^k*x-1=x^k*(x-1)+(x^k-1) by ring,pow_succ]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1 _)]
    linarith only [ih,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 k) (abs_nonneg (x-1))]

end RokickiConstant.Angular.Raw

#print axioms RokickiConstant.Angular.Raw.variance_le_gap
