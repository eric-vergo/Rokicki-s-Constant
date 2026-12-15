/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridWidths

/-! # Lower edit rates with prefix or entrywise divisibility -/

open Filter Real
namespace RokickiConstant.GapModel.MovingMod
open ErdosPrimeSeries

theorem tradeoffLaw_proof : tradeoffLaw := by
  rintro x u hx ⟨⟨hh,hi⟩,A,ha,hb⟩ r hr θ h₀ h₁ t ht
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hh.and hb)
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  let C := max 0 (log (r.den*A*3))
  apply charge_rate (B := fun n ↦ failures x n (depthAt θ n)) h₀.le h₁
    (show 0 ≤ C from le_max_left ..) _ t ht
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0,hlog.eventually_ge_atTop 1]
    with n hn hn₀ hl
  apply windowChargeLaw_proof x u hx r hr A ha n _ _ hn₀
    (fun i hj ↦ hm i (hn.trans hj)) hi
  obtain ⟨hp,hc⟩ := cost_bound (mul_pos hd ha) (n := n) hl
  rw [← log_lt_log_iff hp (by positivity),log_pow,Nat.cast_add,add_mul]
  have hC : log (r.den*A*3) ≤ C := le_max_right ..
  linarith only [hc,depth_lower θ n,afterWidth_lower θ C n,hC]

theorem prefixRateLaw_proof : prefixRateLaw := by
  rintro x u hx ⟨⟨hh,hi⟩,A,ha,hb⟩ r hr θ h₀ h₁ ⟨c,hc,hp⟩ t ht
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((hh.and hb).and hp)
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hs := sub_pos.mpr h₁
  let C := max 0 (log (r.den*A*3)-log c)
  have hcov : ∀ᶠ n : ℕ in atTop,
      n ≤ afterWidth θ C n*(edits x primes n+1)+depthAt θ n*(0+1) := by
    have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 1,hlog.eventually_ge_atTop 1]
      with n hn hn₁ hl
    apply le_trans _ (Nat.le_add_right ..)
    apply shell_cover
    intro j hj hk
    by_contra! hz
    obtain ⟨q,hq,hq',hq''⟩ := (hm j (hn.trans hj)).2
    have hw := window_bound hx hr ha (by omega : 0 < n)
      (fun i he ↦ (hm i (hn.trans he)).1) hi hj hk hq hq' hz
    have hq₀ : 0 < (q:ℝ) := lt_of_lt_of_le (by positivity) hq''
    have h := log_le_log (by positivity) hw
    rw [log_mul hq₀.ne' (by positivity),log_pow] at h
    have hg := log_le_log (by positivity) hq''
    rw [log_mul hc.ne' (by positivity),log_exp] at hg
    have hmon := log_le_log (log_pos (by exact_mod_cast hn₁ : (1:ℝ)<n))
      (log_le_log (by positivity) (Nat.cast_le.mpr hj))
    have hC : log (r.den*A*3)-log c ≤ C := le_max_right ..
    linarith only [h,hg,hC,(cost_bound (mul_pos hd ha) (n := n) hl).2,
      mul_le_mul_of_nonneg_left hmon h₀,afterWidth_lower θ C n,log_pos (by norm_num : (1:ℝ)<2)]
  have h := charge_rate (B := fun _ ↦ 0) h₀ h₁ (show 0 ≤ C from le_max_left ..) hcov
    (t*(1-θ)) ((lt_div_iff₀ hs).mp ht)
  filter_upwards [h] with n hn
  simp only [Nat.cast_zero,mul_zero,add_zero] at hn
  apply le_of_mul_le_mul_left _ hs
  linarith only [hn]

end RokickiConstant.GapModel.MovingMod
