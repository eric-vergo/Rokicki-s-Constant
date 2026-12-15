/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTurnLimitTargets

/-! # Products of complementary and rescaled coordinates -/

open Filter Topology Finset
namespace RokickiConstant.Angular

theorem mean_empty (a : ℕ → ℝ) : productMean a ∅ 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [hn.ne']

theorem complement_mean {a : ℕ → ℝ} {J : Finset ℕ} {c : ℝ}
    (h : ∀ I ⊆ J, productMean a I (c^I.card)) :
    productMean (fun i ↦ 1-a i) J ((1-c)^J.card) := by
  have he (f : ℕ → ℝ) : (∏ i ∈ J, (1-f i)) =
      ∑ I ∈ J.powerset, (-1)^I.card * ∏ i ∈ I, f i := by
    rw [prod_sub (fun _ ↦ 1)]
    simp
  have ht := tendsto_finsetSum J.powerset fun I hI ↦
    (show Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, ∏ u ∈ I, a (i+u)) / N) atTop (𝓝 (c^I.card))
      from h I (mem_powerset.mp hI)).const_mul ((-1:ℝ)^I.card)
  have hc := he (fun _ ↦ c)
  simp only [prod_const] at hc
  rw [← hc] at ht
  apply ht.congr'
  filter_upwards with N
  simp_rw [he (fun j ↦ a (_+j))]
  rw [sum_comm]
  simp only [mul_sum,← mul_div_assoc,← sum_div]

theorem scale_mean (a : ℕ → ℝ) (J : Finset ℕ) :
    productMean (fun i ↦ 2*a i) J 1 ↔ productMean a J ((1/2)^J.card) := by
  have he : productMean (fun i ↦ 2*a i) J 1 ↔
      Tendsto (fun N : ℕ ↦ (2:ℝ)^J.card * ((∑ i ∈ range N, ∏ u ∈ J, a (i+u))/N))
        atTop (𝓝 1) := by
    simp only [productMean,prod_mul_distrib,prod_const,← mul_sum,← mul_div_assoc]
  rw [he]
  constructor
  · intro h
    have ht := h.div_const ((2:ℝ)^J.card)
    simpa only [productMean,mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^J.card ≠ 0),
      one_div,inv_pow] using ht
  · intro h
    unfold productMean at h
    simpa only [← mul_pow,mul_one_div,div_self (by norm_num : (2:ℝ) ≠ 0),one_pow] using
      h.const_mul ((2:ℝ)^J.card)

end RokickiConstant.Angular
