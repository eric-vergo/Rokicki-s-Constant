/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagShell
import research.PrimeLagEnergy

/-! # Equal pairs at every polylogarithmic rank lag from ordinary progression estimates -/

open Filter Real Topology
namespace RokickiConstant.MarkedMoments.Lag

private theorem width_range {A n d : ℕ} (hd : 0 < d) (hl : 257 ≤ log n)
    (hn : (log n)^(A*2+2) ≤ n) (hr : (d:ℝ) ≤ (log n)^A) :
    32*d^2 ≤ n ∧ 0 < lagWidth n d ∧ (lagWidth n d : ℝ) ≤ (log n)^(A*2+2) := by
  have hl' : 1 ≤ log n := by linarith
  have ht : 257 * (d:ℝ)^2 * log n ≤ (log n)^(A*2+2) := by
    rw [pow_add,pow_mul,show (log n)^2 = log n * log n by ring]
    calc
      _ ≤ log n * ((log n)^A)^2 * log n := by gcongr
      _ = _ := by ring
  refine ⟨?_,width_pos hl' hd,(width_bounds hl' hd).2.trans ht⟩
  have h : (32:ℝ)*d^2 ≤ n := by
    refine le_trans ?_ (ht.trans hn)
    nlinarith only [mul_le_mul_of_nonneg_left hl' (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  exact_mod_cast h

theorem primeLag_of_progressions (hv : lagProgressions) : primeLagLaw := by
  have hm := uniform_of_progressions hv
  obtain ⟨V,hv,hs⟩ := hv
  obtain ⟨c,hc,he⟩ := lagEnergyLaw_proof
  refine ⟨c/4,by positivity,fun A ↦ ?_⟩
  have hz := ((hs (A*4)).const_mul 4).add ((log_power_small (A*5)).const_mul 2)
  simp only [mul_zero,add_zero] at hz
  filter_upwards [hm (A*2+2), hv,he, log_top.eventually_ge_atTop 257,
    log_power_le (A*2+2),log_power_le A,cutoff_top.eventually_ge_atTop 4,
    hz.eventually_le_const hc,eventually_gt_atTop 0]
      with n hw hq h hl hn hn' hr hz' hn₀ d hd hD a ha
  have hv' : 0 ≤ V n := by
    obtain ⟨E,hE,_,he⟩ := hq
    exact (Finset.sum_nonneg fun _ _ ↦ hE _).trans he
  obtain ⟨hdn,hH,hH'⟩ := width_range hd hl hn hD
  have hu := h d hd hdn (hw _ hH hH')
  have hd' : d ≤ n := by exact_mod_cast hD.trans hn'
  have hb := balance hr hd' ha hq
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity),pow_mul,pow_mul] at hz'
  have hsmall : 4 * ((d:ℝ)^4 * V n) + 2 * (d:ℝ)^5 ≤ c*n := by
    refine le_trans ?_ hz'
    gcongr
  linarith only [hu,hsmall,mul_le_mul_of_nonneg_left hb (show 0 ≤ (d:ℝ)^4 by positivity)]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.primeLag_of_progressions
