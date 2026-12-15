/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorForward

/-! # A single positive collision test for normality of Rokicki's constant -/

open Real Finset Filter Topology
namespace RokickiConstant.PrimeXor
open GapWords MarkedMoments

private theorem part_le_score {N r : ℕ} (hn : 0 < N) (hr : 0 < r) (hl : r ≤ depth N) :
    (1/2:ℝ)^r * part N 0 r ≤ score N := by
  rw [score_eq]
  refine le_trans ?_ (single_le_sum (f := slice N) (fun _ _ ↦ slice_nonneg _ _)
    (mem_range.mpr hn))
  exact single_le_sum (f := fun i ↦ (1/2:ℝ)^i * part N 0 i)
    (fun _ _ ↦ mul_nonneg (by positivity) (part_nonneg _ _ _)) (mem_Ioc.mpr ⟨hr,hl⟩)

private theorem band_overlap_le (N m B : ℕ) :
    (1/2:ℝ)^B * (overlap (width B N) m (m+1) : ℝ) ≤
      (width B N : ℝ) * weight N m (m+1) := by
  by_cases h : oddPrime (m+1) - oddPrime m ≤ B * depth N
  · rw [mul_comm (width B N : ℝ)]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((band_le (depth_pos N)).mpr h)) (Nat.cast_le.mpr (Nat.sub_le _ _))
      (by positivity) (weight_pos _ _ _).le
  · change ¬oddPrime (m+1) - oddPrime m ≤ width B N at h
    rw [overlap,Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,mul_zero]
    exact mul_nonneg (by positivity) (weight_pos _ _ _).le

/-- A finite bound on the moving mean square for any nonempty lag-one mark.
The guard on the last prime holds for all sufficiently large N. -/
theorem lag_one_le {N B r : ℕ} {J : Finset ℕ} (hj : J.Nonempty) (hs : J ⊆ range r)
    (hn : 0 < N) (hb : 0 < B) (hr : 0 < r) (hl : r ≤ depth N)
    (hg : oddPrime N ≤ 32 * N * (Nat.log 2 N + 1)) :
    (∑ m ∈ range N, DampedRace.score J 1 (depth N) m 0 ^ 2) / N ≤
      score N / ((1/2:ℝ)^r * ((1/2:ℝ)^r * (1/2:ℝ)^B)) + 32/B + 1/N := by
  let u m := DampedRace.score J 1 (depth N) m 0 ^ 2
  let H := width B N
  have hH : 0 < (H:ℝ) := by unfold H width; positivity
  have hu (m) : |u m| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ u m from sq_nonneg _)]
    exact (sq_le_sq.mpr ((DampedRace.score_bound J 1 (depth N) m 0).trans_eq
      abs_one.symm)).trans_eq (one_pow _)
  have hw := (abs_le.mp (DampedRace.remove_weight u hu (K := 1) hn hb hn hg)).2
  simp only [Nat.cast_one,mul_one] at hw
  let a := (∑ m ∈ range (N-1), (overlap H m (m+1) : ℝ) * u m) / (H * (N:ℝ))
  have hp : (1/2:ℝ)^r * ((1/2:ℝ)^B * a) ≤ part N 0 r := by
    rw [part,← mul_div_mul_left _ (N:ℝ) hH.ne']
    unfold a
    rw [← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro m _
    rw [signExpansion_proof _ _ _ _ (depth_pos N)]
    have he : u m ≤ ∑ I ∈ (range r).powerset with I.Nonempty,
        DampedRace.score I 1 (depth N) m 0 ^ 2 :=
      single_le_sum (f := fun I ↦ DampedRace.score I 1 (depth N) m 0 ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_filter.mpr ⟨mem_powerset.mpr hs,hj⟩)
    rw [← mul_assoc ((1/2:ℝ)^B)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (band_overlap_le N m B) he (sq_nonneg _)
      (mul_nonneg (by positivity) (weight_pos _ _ _).le)) (by positivity)).trans_eq (by unfold H; norm_num; ring)
  have ha : a ≤ score N / ((1/2:ℝ)^r * ((1/2:ℝ)^r * (1/2:ℝ)^B)) := by
    rw [le_div_iff₀ (by positivity),mul_comm, mul_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (part_le_score hn hr hl)
  change (∑ m ∈ range N, u m) / N - a ≤ 32 / (B:ℝ) + 1 / N at hw
  change (∑ m ∈ range N, u m) / N ≤ _
  linarith

/-- A vanishing score controls every nonempty sign product of the gap parities. -/
theorem normal_of_score (h : Tendsto score atTop (𝓝 0)) : rokickiConstant.IsNormal 2 := by
  rw [DampedRace.normal_digits,← normal_delta_iff,DampedRace.normal_iff_bias]
  intro J hj
  let r := J.max' hj + 1
  have hr : 0 < r := Nat.succ_pos _
  have hs : J ⊆ range r := fun j hj' ↦ mem_range.mpr (Nat.lt_succ_of_le (le_max' J j hj'))
  let f := DampedRace.character (delta DampedRace.digits) J
  have hf (m) : |f m| ≤ 1 := (DampedRace.abs_character _ _ _).le
  have he (M m) : DampedRace.score J 1 M m 0 = avg f M m := by
    simp only [DampedRace.score,one_mul,avg]
    exact congrArg (· / (M:ℝ)) (sum_congr rfl fun i _ ↦ by
      rw [show m+(0+1)+i=m+i+1 by omega,DampedRace.adjacent])
  rw [Metric.tendsto_nhds]
  intro ε hp
  let δ := ε^2/16
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hb,hB⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat 32).eventually (gt_mem_nhds hd))).exists
  have ht := h.div_const ((1/2:ℝ)^r * ((1/2:ℝ)^r * (1/2:ℝ)^B))
  rw [zero_div] at ht
  have hm := depth_ratio.const_mul 2
  rw [mul_zero] at hm
  filter_upwards [guard_le,eventually_gt_atTop 0,
    DampedRace.log_steps.eventually (eventually_ge_atTop r), ht.eventually (gt_mem_nhds hd),
    (tendsto_const_div_atTop_nhds_zero_nat 1).eventually (gt_mem_nhds hd),
    hm.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with N hg hn hl ht' hn' hm'
  have ha := lag_one_le hj hs hn hb hr hl hg
  simp only [he] at ha
  have hx := avg_sq_le (avg f (depth N)) N 0
  rw [avg_zero (fun m ↦ avg f (depth N) m ^ 2)] at hx
  have hy : |avg (avg f (depth N)) N 0| < ε/2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs]
    refine (hx.trans ha).trans_lt ?_
    refine (add_lt_add (add_lt_add ht' hB) hn').trans ?_
    unfold δ
    nlinarith
  rw [← mul_div_assoc] at hm'
  have hz := (avg_close hf (depth_pos N) N 0).trans_lt hm'
  have hw := abs_sub (avg (avg f (depth N)) N 0)
    (avg (avg f (depth N)) N 0 - avg f N 0)
  rw [sub_sub_cancel] at hw
  rw [Real.dist_eq,sub_zero,DampedRace.bias,← avg_zero]
  exact hw.trans_lt ((add_lt_add hy hz).trans_eq (add_halves ε))

theorem scoreLaw_proof : scoreLaw := ⟨score_of_normal, normal_of_score⟩

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.lag_one_le
#print axioms RokickiConstant.PrimeXor.normal_of_score
#print axioms RokickiConstant.PrimeXor.scoreLaw_proof
