/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorSlices
import research.PrimeXorRank

/-! # Normality makes the single prime XOR score vanish -/

open Real Finset Filter Topology
namespace RokickiConstant.PrimeXor

private theorem part_limit (h : rokickiConstant.IsNormal 2) (k r : ℕ) :
    Tendsto (fun N ↦ part N k r) atTop (𝓝 0) := by
  let T := (range r).powerset.filter (fun J ↦ J.Nonempty)
  have ht := tendsto_finsetSum T fun J hJ ↦ movingSquareLaw_proof h J (mem_filter.mp hJ).2 k
  simp only [sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ part_nonneg _ _ _) (Eventually.of_forall fun N ↦ ?_)
  rw [part, ← sum_div, sum_comm (s := T)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N (k+1)))
    (fun _ _ _ ↦ by positivity))
  apply sum_le_sum
  intro m _
  rw [signExpansion_proof _ _ _ _ (depth_pos N)]
  exact (mul_le_of_le_one_left (by positivity) (weight_le_one _ _ _)).trans
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))

private theorem slice_limit (h : rokickiConstant.IsNormal 2) (k : ℕ) :
    Tendsto (fun N ↦ slice N k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/2 := by positivity
  obtain ⟨R,hr⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds hp)).exists
  have ht := tendsto_finsetSum (Ioc 0 R) fun r _ ↦ (part_limit h k r).const_mul ((1/2:ℝ)^r)
  simp only [mul_zero,sum_const_zero] at ht
  filter_upwards [DampedRace.log_steps.eventually (eventually_ge_atTop R),
    ht.eventually (gt_mem_nhds hp)] with N hn hs
  change R ≤ depth N at hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (slice_nonneg _ _)]
  have hu : Ioc 0 (depth N) = Ioc 0 R ∪ Ioc R (depth N) := by ext; simp; omega
  rw [slice,hu,sum_union (show Disjoint (Ioc 0 R) (Ioc R (depth N)) from
    disjoint_left.mpr fun _ ha hb ↦ (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2)]
  have htail := (sum_le_sum (s := Ioc R (depth N)) fun r _ ↦
    mul_le_of_le_one_right (show 0 ≤ (1/2:ℝ)^r by positivity)
      ((part_le_mass N k r).trans (mass_le_one _ _))).trans (geom_interval _ _ hn)
  exact (add_lt_add hs (htail.trans_lt hr)).trans_eq (add_halves ε)

/-- Truncate the lag first. Its tail is bounded by the first weighted rank moment. -/
theorem score_of_normal (h : rokickiConstant.IsNormal 2) : Tendsto score atTop (𝓝 0) := by
  obtain ⟨C,_,hw⟩ := weightedRankBound_proof
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/2 := by positivity
  obtain ⟨T,ht,ht'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hp))).exists
  have hf := tendsto_finsetSum (range T) fun k _ ↦ slice_limit h k
  simp only [sum_const_zero] at hf
  filter_upwards [eventually_ge_atTop T,hw,hf.eventually (gt_mem_nhds hp)] with N hn hN hs
  have hn' : 0 < N := ht.trans_le hn
  let S := (range N).filter (T ≤ ·)
  have htail : ∑ k ∈ S, slice N k ≤ C/T := by
    rw [le_div_iff₀ (by positivity),sum_mul]
    calc
      _ ≤ ∑ k ∈ S, mass N k * k := by
        apply sum_le_sum
        intro k hk
        exact mul_le_mul (slice_le_mass _ _) (Nat.cast_le.mpr (mem_filter.mp hk).2)
          (by positivity) ((slice_nonneg _ _).trans (slice_le_mass _ _))
      _ ≤ ∑ k ∈ range N, mass N k * k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
          mul_nonneg ((slice_nonneg _ _).trans (slice_le_mass _ _)) (by positivity)
      _ ≤ C := by
        simp only [mass,div_mul_eq_mul_div,← sum_div,sum_mul]
        exact (div_le_iff₀ (by positivity)).mpr hN
  rw [Real.dist_eq,sub_zero,score_eq,abs_of_nonneg (sum_nonneg fun _ _ ↦ slice_nonneg _ _)]
  have hu : range N = range T ∪ S := by ext; simp [S]; omega
  rw [hu,sum_union (show Disjoint (range T) S from disjoint_left.mpr
    fun _ ha hb ↦ (mem_range.mp ha).not_ge (mem_filter.mp hb).2)]
  exact (add_lt_add hs (htail.trans_lt ht')).trans_eq (add_halves ε)

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.score_of_normal
