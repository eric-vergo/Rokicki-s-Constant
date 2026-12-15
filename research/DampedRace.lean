/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DampedRaceTail
import research.DuplicateRacePhysical

/-! # Binary normality at one or two fixed rank weights -/

open Real Finset Filter Topology
namespace RokickiConstant.DampedRace
open GapWords MarkedMoments

private theorem bound_zero (h : rokickiConstant.IsNormal 2) : bound 0 := by
  have hh := (normal_iff_bias _).mp (normal_digits.mp h).delta
  intro J hj ε he
  filter_upwards [Metric.tendsto_nhds.mp (hh J hj) ε he] with N hn
  rw [Real.dist_eq,sub_zero] at hn
  exact hn.le.trans_eq (zero_add _).symm

private theorem damped_limit (h : rokickiConstant.IsNormal 2) {J : Finset ℕ} (hj : J.Nonempty)
    {t : ℝ} (ht : |t| = 1/3) : Tendsto (race J t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hh : 0 < ε/2 := by positivity
  filter_upwards [race_bound hj ht le_rfl (bound_zero h) hh,bound_zero h J hj _ hh]
    with N hn hb
  rw [Real.dist_eq,sub_zero]
  have h' := abs_add_le (race J t N - t * bias (delta digits) J N) (t * bias (delta digits) J N)
  rw [sub_add_cancel, abs_mul, ht] at h'
  linarith

private theorem bound_step (h : lower) {A : ℝ} (ha : 0 ≤ A) (hb : bound A) : bound (A/2) := by
  intro J hj ε he
  have hp : 0 < ε/6 := by positivity
  filter_upwards [race_bound hj (show |(1/3:ℝ)| = 1/3 by norm_num) ha hb hp,
    race_bound hj (show |(-1/3:ℝ)| = 1/3 by norm_num) ha hb hp,h J hj _ hp]
    with N hu hv ⟨h₁,h₂⟩
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hu).2,(abs_le.mp hv).2]

theorem normal_of_lower (h : lower) : rokickiConstant.IsNormal 2 := by
  have hb (n : ℕ) : bound ((1/2:ℝ)^n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      intro J _ ε he
      filter_upwards [eventually_gt_atTop 0] with N hn
      rw [bias, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_character, sum_const,card_range,nsmul_eq_mul,mul_one]
      nlinarith [Nat.cast_nonneg (α:=ℝ) N]
    | succ n ih =>
      rw [pow_succ,mul_one_div]
      exact bound_step h (by positivity) ih
  rw [normal_digits,← normal_delta_iff,normal_iff_bias]
  intro J hj
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/2 := by positivity
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).eventually (gt_mem_nhds hp)).exists
  filter_upwards [hb n J hj _ hp] with N hN
  rw [Real.dist_eq,sub_zero]
  linarith

theorem duplicate_of_cancellation (h : cancellation) : duplicateUpper := by
  intro J hj
  let D := J.max' hj + 1
  refine ⟨D, fun j h ↦ Nat.lt_succ_of_le (le_max' _ _ h),?_⟩
  intro i j hij ε he
  obtain ⟨I,hI,hu⟩ := duplicate_marker hj (show 0 < D from Nat.succ_pos _) hij
  rw [hu]
  exact (h I hI).eventually_le_const he

theorem normal_of_duplicate (h : duplicateUpper) : rokickiConstant.IsNormal 2 := by
  apply normal_of_tests
  intro J hj K
  obtain ⟨D,_,hu⟩ := h J hj
  refine ⟨fun N ↦ Nat.log 2 N + 1,D,1/3,1/2,le_rfl,?_,?_⟩
  · exact (log_steps.eventually (eventually_ge_atTop K)).mono
      fun N hn ↦ ⟨hn,diagonal_le _ _⟩
  · simpa only [width,pow_two] using hu

theorem dampedRaceLaw_proof : dampedRaceLaw := by
  have hc : rokickiConstant.IsNormal 2 → cancellation :=
    fun h _ hj ↦ damped_limit h hj (by norm_num)
  refine ⟨⟨?_,normal_of_lower⟩,hc,fun h ↦ normal_of_duplicate (duplicate_of_cancellation h)⟩
  intro h J hj ε he
  have hu := damped_limit h hj (show |(-1/3:ℝ)| = 1/3 by norm_num)
  exact ((hc h J hj).eventually_const_le (neg_lt_zero.mpr he)).and
    (hu.eventually_const_le (neg_lt_zero.mpr he))

theorem duplicateLaw_proof : duplicateLaw :=
  ⟨⟨fun h ↦ duplicate_of_cancellation (dampedRaceLaw_proof.2.mp h),normal_of_duplicate⟩,
    normal_of_physical⟩

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.dampedRaceLaw_proof
#print axioms RokickiConstant.DampedRace.duplicateLaw_proof
