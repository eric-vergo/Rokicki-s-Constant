/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankMinimumTargets
import research.GapRankLower
import research.GapRankCeiling

/-! # The critical exponent and the open normalized limsup -/

open Finset Filter Real
namespace RokickiConstant.GapCarry

theorem shortRankSum_attained (N : ℕ) :
    ∃ f, shortCode N f ∧ (∑ i ∈ Ico N (2*N), f i) = shortRankSum N := by
  have h : shortCode N id := fun _ _ _ _ _ he ↦ congrArg _ he
  exact Nat.sInf_mem (s := {m : ℕ | ∃ f, shortCode N f ∧ (∑ i ∈ Ico N (2*N), f i) = m})
    ⟨_,id,h,rfl⟩

theorem shortRankSum_le {N : ℕ} {f : ℕ → ℕ} (hf : shortCode N f) :
    (shortRankSum N:ℝ) ≤ ∑ i ∈ Ico N (2*N), (f i:ℝ) := by
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (Nat.sInf_le (s := {m : ℕ | ∃ g, shortCode N g ∧
    (∑ i ∈ Ico N (2*N), g i) = m}) ⟨f,hf,rfl⟩)

theorem shortRank_lower {s : ℝ} (hs : s < 1) :
    ∀ᶠ N : ℕ in atTop, (log N)^s ≤ shortRank N := by
  filter_upwards [shortRankLower_proof s hs,eventually_gt_atTop 0] with N h hn
  obtain ⟨f,hf,he⟩ := shortRankSum_attained N
  rw [shortRank,le_div_iff₀ (by positivity),mul_comm,← he,Nat.cast_sum]
  exact h f hf

theorem shortRank_upper : ∀ᶠ N : ℕ in atTop, shortRank N ≤ log N / log 2 := by
  filter_upwards [shortRankUpper_proof,eventually_gt_atTop 0] with N h hn
  obtain ⟨f,hf,he⟩ := h
  rw [shortRank,div_le_iff₀ (by positivity),mul_comm,← mul_div_assoc]
  exact (shortRankSum_le hf).trans he

theorem shortRankExponent_proof : shortRankExponent := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hll := tendsto_log_atTop.comp hl
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    obtain ⟨s,hb',hs⟩ := exists_between hb
    filter_upwards [shortRank_lower hs,hll.eventually_gt_atTop 0,hl.eventually_gt_atTop 0]
      with N hu hx hy
    change 0 < log N at hy
    apply hb'.trans_le
    rw [le_div_iff₀ (show 0 < log (log N) from hx),← log_rpow hy]
    exact log_le_log (by positivity) hu
  · intro b hb
    have ht := ((tendsto_const_nhds (x := log (log 2))).div_atTop hll).const_sub 1
    rw [sub_zero] at ht
    filter_upwards [shortRank_upper,shortRank_lower (s := 0) zero_lt_one,
      hll.eventually_gt_atTop 0,hl.eventually_gt_atTop 0,ht.eventually_lt_const hb]
      with N hu hz hx hy h
    change 0 < log N at hy
    change 0 < log (log N) at hx
    have hh := log_le_log ((show 0 < log N^(0:ℝ) by positivity).trans_le hz) hu
    rw [log_div hy.ne' (log_pos (by norm_num : (1:ℝ)<2)).ne'] at hh
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hh hx.le) ?_
    rw [sub_div,div_self hx.ne']
    exact h

theorem shortRankLimsup_proof : shortRankLimsup := by
  intro h
  apply shortRankCriterion_proof
  intro ε he
  have hu : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ ↦ shortRank N/log N) := by
    refine isCoboundedUnder_le_of_eventually_le _ (x := 0) ?_
    filter_upwards [eventually_gt_atTop 1] with N hn
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
    unfold shortRank
    positivity
  have hh := frequently_lt_of_lt_limsup hu ((sub_lt_self _ he).trans_le h)
  refine (hh.and_eventually (eventually_gt_atTop 1)).mono ?_
  rintro N ⟨hv,hn⟩ f hf
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  rw [shortRank,div_div] at hv
  exact ((lt_div_iff₀ (by positivity)).mp hv).le.trans (shortRankSum_le hf)

end RokickiConstant.GapCarry
