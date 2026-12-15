/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.AveragedRaceTail
import research.DuplicateRaceTransfer

/-! # Equivalence of an averaged upper bound on signed physical races and binary normality -/

open Real Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.DampedRace
open GapWords MarkedMoments

private theorem duplicate_limit (h : Normal digits) {J : Finset ℕ} (hj : J.Nonempty)
    {D : ℕ} (hd : 0 < D) (i j : ℕ) :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, duplicate J D i j m) / N) atTop
      (𝓝 (if j = i then (1:ℝ) else 0)) := by
  split
  · rename_i hi
    subst j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    have e (m : ℕ) : duplicate J D i i m = 1 := by
      rw [duplicate,← sq, ← sq_abs, abs_marked, one_pow]
    simp [e,hn.ne']
  · rename_i hi
    obtain ⟨I,hI,he⟩ := duplicate_marker hj hd (Ne.symm hi)
    simp only [he,marked_eq]
    exact (normal_iff_bias digits).mp h I hI

/-- For fixed lag and fixed number of shifts the unweighted square has mean 1/M.
The product offsets may overlap between copies. -/
theorem score_limit (h : Normal digits) {J : Finset ℕ} (hj : J.Nonempty)
    {D M : ℕ} (hd : 0 < D) (hm : 0 < M) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, score J D M m k ^ 2) / N)
      atTop (𝓝 (1 / (M:ℝ))) := by
  let I := shift J 0 ∆ shift J (k+1)
  have hi : I.Nonempty := shift_distinct hj (by omega : 0 ≠ k+1)
  have he (m i : ℕ) : marked J (m+D*i) * marked J (m+(k+1)+D*i) = marked I (m+D*i) := by
    unfold I
    rw [← marker_mul, ← marker_shift, ← marker_shift,
      show m+(k+1)+D*i=m+D*i+(k+1) by omega]
    simp only [Nat.add_zero]
  have ht := (tendsto_finsetSum (range M) fun i _ ↦
    tendsto_finsetSum (range M) fun j _ ↦ duplicate_limit h hi hd i j).div_const ((M:ℝ)^2)
  have huv : (∑ i ∈ range M, ∑ j ∈ range M, if j=i then (1:ℝ) else 0) / (M:ℝ)^2 =
      1 / (M:ℝ) := by
    have e (i : ℕ) (hi : i ∈ range M) : (∑ j ∈ range M, if j=i then (1:ℝ) else 0) = 1 :=
      by rw [sum_ite_eq',ite_eq_left hi]
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [huv] at ht
  apply ht.congr'
  filter_upwards with N
  simp only [score,he,div_pow,sq (∑ _ ∈ range M, _),sum_mul,mul_sum,
    ← sum_div,duplicate]
  rw [sum_comm (s := range N) (t := range M)]
  simp only [sum_comm (s := range N) (t := range M)]
  rw [sum_comm (s := range M) (t := range M)]
  ring

private theorem tally_split (J : Finset ℕ) {D M H N T : ℕ} (hh : 0 < H)
    (hf : ∀ k ∈ range T, (∑ m ∈ range N, score J D M m k ^ 2) / N ≤ 2 / (M:ℝ)) :
    tally J D M H N 1 ≤ 2 * T / (M:ℝ) +
      ∑ k ∈ range N with T ≤ k,
        (∑ m ∈ range (N-(k+1)), (overlap H m (m+(k+1)) : ℝ)) / (H * (N:ℝ)) := by
  rw [tally_eq]
  simp only [one_pow, one_mul]
  rw [← sum_filter_add_sum_filter_not (range N) (fun k ↦ T ≤ k),add_comm]
  apply add_le_add
  · have he : 2 * T / (M:ℝ) = ∑ _ ∈ range T, (2:ℝ) / M := by
      rw [sum_const,card_range,nsmul_eq_mul]; ring
    rw [he]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show ((range N).filter (fun k ↦ ¬T ≤ k)) ⊆ range T from
        fun _ h ↦ mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2))
      (fun _ _ _ ↦ by positivity))
    apply sum_le_sum
    intro k hk
    have h := hf k (mem_range.mpr (lt_of_not_ge (mem_filter.mp hk).2))
    apply le_trans _ h
    have e : (∑ m ∈ range N, score J D M m k ^ 2) / N =
        (∑ m ∈ range N, H * score J D M m k ^ 2) / (H * (N:ℝ)) := by
      rw [← mul_sum, mul_div_mul_left _ _ (by positivity : (H:ℝ) ≠ 0)]
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine le_trans (sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
      (show (overlap H m (m+(k+1)) : ℝ) ≤ H from Nat.cast_le.mpr (Nat.sub_le _ _))
        (sq_nonneg _)) ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      (fun _ _ _ ↦ by positivity)
  · apply sum_le_sum
    intro k _
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro m _
    exact mul_le_of_le_one_right (by positivity) ((sq_le_sq.mpr
      ((score_bound J D M m k).trans_eq (abs_one.symm))).trans_eq (one_pow _))

theorem averaged_of_normal (h : rokickiConstant.IsNormal 2) : averagedUpper := by
  intro J hj K
  let D := J.max' hj + 1
  let B := K + 1
  refine ⟨B, Nat.le_succ _, D, fun j h ↦ Nat.lt_succ_of_le (le_max' _ _ h), ?_⟩
  intro ε he
  obtain ⟨C,_,hc⟩ := rankTailLaw_proof B (Nat.succ_pos _)
  have he' : 0 < ε/2 := by positivity
  obtain ⟨T,ht,hT⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds he'))).exists
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (2*T:ℝ)).eventually
    (gt_mem_nhds he')] with M hm hM
  have hf : ∀ᶠ N in atTop, ∀ k ∈ range T,
      (∑ m ∈ range N, score J D M m k ^ 2) / N ≤ 2 / (M:ℝ) := by
    refine (Finset.eventually_all _).mpr fun k _ ↦ ?_
    exact (score_limit (normal_digits.mp h) hj (show 0 < D from Nat.succ_pos _) hm k).eventually_le_const
      (div_lt_div_of_pos_right (by norm_num) (by positivity))
  filter_upwards [hf,hc] with N hf hc
  have hh : 0 < width B N := by unfold width B; positivity
  refine (tally_split J hh hf).trans ?_
  exact (add_le_add hM.le ((hc T ht).trans hT.le)).trans_eq (by ring)

theorem normal_of_averaged (h : averagedUpper) : rokickiConstant.IsNormal 2 := by
  apply normal_of_average
  intro J hj K
  obtain ⟨B,hb,D,_,hu⟩ := h J hj K
  refine ⟨fun _ ↦ B,D,1,by norm_num,?_⟩
  intro ε he
  exact (hu ε he).mono fun _ hM ↦ hM.mono fun _ hN ↦ ⟨hb,hN⟩

theorem averagedRaceLaw_proof : averagedRaceLaw :=
  ⟨averaged_of_normal,normal_of_averaged⟩

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.averagedRaceLaw_proof
