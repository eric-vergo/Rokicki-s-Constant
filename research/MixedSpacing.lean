/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedSpacingGrid
import research.MixedSpacingOffset

/-! # Two close returns force an excluded binary grid approximation -/

open Filter Real Topology
namespace RokickiConstant.MixedPower

private theorem absorb (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 2*n * (1 / (2:ℝ)^(δ*n)) < 1 / (2:ℝ)^((δ/2)*n) := by
  have ht := tendsto_self_mul_const_pow_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num : (1:ℝ)<2) (half_pos hδ)))
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  rw [inv_pow, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv] at hn
  have he : (2:ℝ)^(δ*n) = 2^((δ/2)*n) * 2^((δ/2)*n) := by
    rw [← rpow_add (by norm_num), ← add_mul, add_halves]
  rw [he]
  field_simp at hn ⊢
  linarith

theorem eliminate {n m a d e k : ℕ} {r : ℝ}
    (hd : 3^d ≤ k) (he : 3^e ≤ k) (h₁ : shiftHit n (m+d) r)
    (h₂ : shiftHit (n+a) (m+e) r) :
    let q := ((2:ℤ)^a * 3^d - 3^e).natAbs
    ∃ j : ℤ, |(q:ℝ)*2^n*rokickiConstant - j| ≤ 2*k*r := by
  intro q
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  let z := (2:ℤ)^a * 3^d - 3^e
  let l := (3:ℤ)^d*y - 3^e*x
  have hh : |(z:ℝ)*2^n*rokickiConstant - l| ≤ 2*k*r := by
    have hdx := mul_le_mul (by exact_mod_cast he : (3:ℝ)^e ≤ k) hx
      (abs_nonneg _) (Nat.cast_nonneg _)
    have hey := mul_le_mul (by exact_mod_cast hd : (3:ℝ)^d ≤ k) hy
      (abs_nonneg _) (Nat.cast_nonneg _)
    rw [← abs_of_pos (by positivity : (0:ℝ)<3^e),← abs_mul] at hdx
    rw [← abs_of_pos (by positivity : (0:ℝ)<3^d),← abs_mul] at hey
    refine le_trans ?_ (((abs_sub _ _).trans (add_le_add hey hdx)).trans_eq (by ring))
    unfold z l
    push_cast
    rw [pow_add,pow_add,pow_add]
    exact le_of_eq (congrArg abs (by ring))
  rcases le_total 0 z with hz|hz
  · exact ⟨l,by rw [show (q:ℝ) = z by exact_mod_cast (show (q:ℤ) = z by omega)]; exact hh⟩
  · refine ⟨-l,?_⟩
    have heq : (q:ℝ) = -(z:ℝ) := by
      have hq : (q:ℤ) = -z := by omega
      exact_mod_cast hq
    rw [heq,Int.cast_neg,neg_mul,neg_mul,neg_sub_neg,abs_sub_comm]
    exact hh

theorem shiftSpacing_of_grid (h : Stammer.proportionalGridLaw) : shiftSpacingLaw := by
  intro δ hδ
  filter_upwards [shift_grid h (δ/2) (half_pos hδ), absorb δ hδ] with n hn hsmall
  intro m a d e hc h₁ h₂
  by_contra hne
  obtain ⟨hp,hs⟩ := offset_period hc hne
  obtain ⟨y,hy⟩ := h₂
  have ht := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^(δ*n))
    (rpow_le_rpow_of_exponent_le (by norm_num)
      (show δ*n ≤ δ*(n+a : ℝ) by nlinarith [show (0:ℝ) ≤ a by positivity]))
  obtain ⟨k,hk⟩ := eliminate hc.2.1 hc.2.2.1 h₁ ⟨y,hy.trans ht⟩
  exact (hn _ hp hs k).not_gt (hk.trans_lt hsmall)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.shiftSpacing_of_grid
