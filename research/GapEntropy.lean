/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropyUpper
import research.GapEntropyLower

/-! # Entropy rate for uniform quantizations of the true prime tail -/

open Finset Filter Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

theorem tail_entropy_upper {N : ℕ} (hn : 1 < N) {w : ℝ} (hw : 0 < w) :
    shellEntropy N (fun i ↦ ⌊gapTail i/w⌋₊) ≤
      log (log N/w) + ((primeTail (2*N)-primeTail N)/(N*log N) + 1/(log N/w)) := by
  have hp : 0 < N := by omega
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have ht : ∑ i ∈ Ico N (2*N), (⌊gapTail i/w⌋₊:ℝ) ≤ (primeTail (2*N)-primeTail N)/w := by
    refine (sum_le_sum (fun i _ ↦ Nat.floor_le (div_nonneg (gapTail_positive i).le hw.le))).trans_eq ?_
    rw [← sum_div]
    simp only [show ∑ i ∈ Ico N (2*N), gapTail i = primeTail (2*N)-primeTail N by
      simpa using sum_terminal N 0]
  refine (entropy_geometric hp _ (by positivity : 0 < log N/w)).trans ?_
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right
    (add_le_add_left (div_le_div_of_nonneg_right ht (by positivity)) _) (by positivity)).trans_eq ?_)
  field_simp

theorem tailEntropyLaw_proof : tailEntropyLaw := by
  intro w hw ht
  have hl := tendsto_log_atTop.comp ht
  refine tendsto_order.2 ⟨fun b hb ↦ ?_,fun b hb ↦ ?_⟩
  · let s := (max 0 b + 1)/2
    have hs : s < 1 := by unfold s; linarith [max_lt_iff.mpr ⟨zero_lt_one,hb⟩]
    have hs' : 0 ≤ s := by unfold s; positivity
    have hb' : b < s := by unfold s; linarith [le_max_right (0:ℝ) b]
    obtain ⟨d,hd,hv⟩ := tail_entropy_lower hs hs' (sub_pos.mpr hb')
    have hm : Tendsto (fun N : ℕ ↦ w N/log N) atTop (𝓝 0) := by
      simpa only [Pi.inv_def,inv_div] using ht.inv_tendsto_atTop
    filter_upwards [hv,hw,hm.eventually_le_const hd,ht.eventually_gt_atTop 1] with N hN hw' hd' h₁
    refine (lt_div_iff₀ (log_pos h₁)).mpr ?_
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (show b < (1-(s-b))*s by nlinarith) (log_pos h₁)) (hN _ hw' hd')
  · have hy := shellTailLaw_proof (fun _ ↦ 0) (by simp)
    have hm := (hy.add (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop ht)).div_atTop hl
    filter_upwards [hw,ht.eventually_gt_atTop 1,eventually_gt_atTop 1,
      hm.eventually_lt_const (sub_pos.mpr hb)] with N hw' h₁ hn he
    have ht' := tail_entropy_upper hn (zero_lt_one.trans_le hw')
    have hp := log_pos h₁
    simp only [Function.comp_apply,Nat.add_zero] at he
    rw [div_lt_iff₀ hp] at he ⊢
    linarith

theorem integerEntropyLaw_proof : integerEntropyLaw := by
  simpa [integerEntropyLaw] using tailEntropyLaw_proof (fun _ ↦ 1) (by simp)
    (by simpa [Function.comp_def] using (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))

end RokickiConstant.GapCarry
