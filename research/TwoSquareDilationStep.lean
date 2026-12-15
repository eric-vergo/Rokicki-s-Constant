/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.TwoSquareDyadicMass

/-! # Eliminating one dyadic difference modulo bounded functions -/

open Finset
namespace RokickiConstant.TwoSquare

private theorem root {A : ℕ → ℝ} {a C L : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, |A n| ≤ L*n)
    (h : ∀ n, |A (2*n) - 2*A n + a*B n| ≤ C) : a = 0 := by
  let E (j : ℕ) := 2*A (2^j)/2^j - 2*A 1 + a*mass j
  have bound (j : ℕ) : |E j| ≤ 2*C-2*C/2^j := by
    induction j with
    | zero => simp [E,mass]
    | succ j ih =>
      have he : E (j+1) = E j + (A (2*2^j)-2*A (2^j)+a*B (2^j))/2^j := by
        unfold E mass
        rw [Finset.sum_range_succ,pow_succ',pow_succ']
        field_simp
        ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^j)]
      apply le_trans (add_le_add ih (div_le_div_of_nonneg_right (h (2^j)) (by positivity)))
      rw [pow_succ]
      field_simp
      exact le_of_eq (by ring)
  by_contra hne
  obtain ⟨j,hj⟩ := mass_large ((2*C + 2*L + 2*|A 1|)/|a|)
  have hp := (div_lt_iff₀ (abs_pos.mpr hne)).mp hj
  have hl : |2*A (2^j)/2^j| ≤ 2*L := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^j),abs_mul,
      abs_of_pos (by norm_num : 0 < (2:ℝ)),div_le_iff₀ (by positivity)]
    have hb := ha (2^j)
    push_cast at hb
    linarith
  have ht : |a| * mass j ≤ |a*mass j| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
  have hb : |E j| ≤ 2*C := (bound j).trans (sub_le_self _ (by positivity))
  have hu := abs_sub (E j) (2*A (2^j)/2^j)
  have hv := abs_add_le (E j - 2*A (2^j)/2^j) (2*A 1)
  rw [show E j - 2*A (2^j)/2^j + 2*A 1 = a*mass j by unfold E; ring,
    abs_mul (2:ℝ),abs_of_pos (by norm_num : 0 < (2:ℝ))] at hv
  linarith

theorem eliminate {A : ℕ → ℝ} {a C L : ℝ} {M : ℕ} (hC : 0 ≤ C) (hL : 0 < L)
    (ha : ∀ n, |A n| ≤ L*B (M*n))
    (h : ∀ n, |A (2*n) - 2*A n + a*B n| ≤ C) : a = 0 ∧ ∀ n, |A n| ≤ C := by
  have he : a = 0 := by
    apply root (L := L*M) hC _ h
    intro n
    apply (ha n).trans
    exact (mul_le_mul_of_nonneg_left (B_le _) hL.le).trans_eq (by push_cast; ring)
  refine ⟨he,?_⟩
  simp only [he,zero_mul,add_zero] at h
  intro n
  by_contra! hn
  have hg (j : ℕ) : (2:ℝ)^j*(|A n|-C) ≤ |A (2^j*n)| - C := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht := abs_sub_abs_le_abs_sub (2*A (2^j*n)) (A (2*(2^j*n)))
      rw [abs_sub_comm,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
      rw [show 2^(j+1)*n = 2*(2^j*n) by ring,pow_succ]
      linarith [h (2^j*n)]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (L/(|A n|-C)) (by norm_num : (1:ℝ)<2)
  have ht := (div_lt_iff₀ (sub_pos.mpr hn)).mp hj
  apply prohibit_dense (M*(2^j*n))
  intro k
  apply le_of_mul_le_mul_left _ hL
  rw [show 2^k*(M*(2^j*n)) = M*(2^(k+j)*n) by rw [pow_add]; ring]
  have hu := hg (k+j)
  rw [pow_add] at hu
  linarith [ha (2^(k+j)*n),mul_lt_mul_of_pos_left ht (by positivity : 0 < (2:ℝ)^k)]

end RokickiConstant.TwoSquare
