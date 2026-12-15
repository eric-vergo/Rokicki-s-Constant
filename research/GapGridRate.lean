/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridCost

/-! # Lower shell rate for every rational correction -/

open Filter Real
namespace RokickiConstant.GapModel.MovingMod
open LiftCount ErdosPrimeSeries

lemma rate_of_cost {E : ℕ → ℝ} {K : ℝ} (h : ∀ᶠ n : ℕ in atTop,
    n*log 2 ≤ (E n+1)*(log (log n)+K)) (c : ℝ) (hc : c < log 2) :
    ∀ᶠ n : ℕ in atTop, c*n ≤ E n*log (log n) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := tendsto_log_atTop.comp hn
  have hy := tendsto_log_atTop.comp hl
  have hd : Tendsto (fun n : ℕ ↦ 1+K/log (log n)) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := K)).div_atTop hy).const_add 1
  have ht : Tendsto (fun n : ℕ ↦ log 2/(1+K/log (log n)) - log n/n) atTop
      (nhds (log 2)) := by
    simpa using ((tendsto_const_nhds (x := log 2)).div hd one_ne_zero).sub
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn)
  filter_upwards [h,hl.eventually_gt_atTop 0,hy.eventually_gt_atTop 0,hd.eventually (lt_mem_nhds zero_lt_one),
    ht.eventually (lt_mem_nhds hc)] with n hb hL hY hD hC
  change 0 < log (log n) at hY
  change 0 < 1+K/log (log n) at hD
  change c < log 2/(1+K/log (log n)) - log n/n at hC
  have h₀ : (n:ℝ) ≠ 0 := by
    intro he
    simp [he] at hY
  have h₁ := mul_le_mul_of_nonneg_right (lt_sub_iff_add_lt.mp hC).le
    (Nat.cast_nonneg (α := ℝ) n)
  rw [add_mul,div_mul_cancel₀ _ h₀,div_mul_eq_mul_div] at h₁
  have h₂ : log 2*n/(1+K/log (log n)) ≤ (E n+1)*log (log n) := by
    rw [div_le_iff₀ hD,mul_assoc, mul_add,mul_one,mul_div_cancel₀ _ hY.ne']
    rwa [mul_comm (log 2)]
  linarith [h₁.trans h₂,log_le_sub_one_of_pos (show 0 < log n from hL)]

theorem individualRateLaw_proof : individualRateLaw := by
  rintro x u hx ⟨⟨he,hi⟩,A,ha,hb⟩ r hr c hc
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  apply rate_of_cost (K := log (r.den*A*3)+log 2) _ c hc
  obtain ⟨m,hm⟩ := eventually_atTop.mp (he.and hb)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0,ht.eventually_ge_atTop 1]
    with n hn hn₀ hl
  change 1 ≤ log n at hl
  apply (shellCostLaw_proof x u hx r hr A ha n hn₀
    (fun i hj ↦ hm i (hn.trans hj)) hi).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← add_assoc,← log_mul (by linarith : log n ≠ 0) (by positivity)]
  apply add_le_add_left
  have hp : 0 < log (2*n)+1 := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_pos (by norm_num : (1:ℝ) < 2)]
  apply log_le_log (by positivity)
  rw [show log n * ((r.den:ℝ)*A*3) = r.den*A*(3*log n) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [log_mul (by norm_num) (by positivity)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem belowRateLaw_proof : belowRateLaw := by
  rintro ⟨x,u,c,hx,he,hc,hf⟩ ⟨s,hs⟩
  have h := individualRateLaw_proof x u hx he (u-s) (by rw [Rat.cast_sub,hs]) c hc
  obtain ⟨_,hlt,hle⟩ := (hf.and_eventually h).exists
  exact hlt.not_ge hle

end RokickiConstant.GapModel.MovingMod
