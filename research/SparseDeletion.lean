/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SparseDeletionTargets

/-! # Sparse deletions preserve all fixed-word frequencies -/

open Filter Topology Finset
namespace RokickiConstant.SparseDeletion

private theorem sample_le {s : ℕ → ℕ} (hs : StrictMono s) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (n : ℕ) : ∑ i ∈ range n, f (s i) ≤ ∑ i ∈ range (s n), f i := by
  rw [← sum_image (f := f) (g := s) hs.injective.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ hf i)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (hs (mem_range.mp hi))

private theorem sample_gap {s : ℕ → ℕ} (hs : StrictMono s) (f : ℕ → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    |(∑ i ∈ range n, f (s i)) - ∑ i ∈ range n, f i| ≤ ((s n - n : ℕ) : ℝ) := by
  have hsn : n ≤ s n := hs.id_le n
  have h₁ := sample_le hs f (fun i ↦ (hf i).1) n
  have h₂ := sample_le hs (fun i ↦ 1 - f i) (fun i ↦ sub_nonneg.mpr (hf i).2) n
  have h₃ := sum_le_sum_of_subset_of_nonneg (f := f) (range_mono hsn)
    (fun i _ _ ↦ (hf i).1)
  have h₄ := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ 1 - f i) (range_mono hsn)
    (fun i _ _ ↦ sub_nonneg.mpr (hf i).2)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h₂ h₄
  rw [Nat.cast_sub hsn, abs_le]
  constructor <;> linarith

private theorem drift_mono {s : ℕ → ℕ} (hs : StrictMono s) :
    Monotone (fun n ↦ s n - n) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have : s n < s (n + 1) := hs (Nat.lt_succ_self n)
  omega

private theorem hit_error {s : ℕ → ℕ} (hs : StrictMono s) (d : ℕ → ℕ)
    {L : ℕ} (w : Fin L → ℕ) (t : ℕ) :
    |(if ∀ i, d (s (t + (i : Fin L))) = w i then (1 : ℝ) else 0) -
      (if ∀ i, d (s t + (i : Fin L)) = w i then 1 else 0)| ≤
      ((s (t + L) - (t + L) : ℕ) : ℝ) - ((s t - t : ℕ) : ℝ) := by
  have hm := drift_mono hs (Nat.le_add_right t L)
  rcases hm.eq_or_lt with he | hl
  · have ha (i : Fin L) : s (t + i) = s t + i := by
      have h₁ := drift_mono hs (Nat.le_add_right t (i : ℕ))
      have h₂ := drift_mono hs (show t + (i : ℕ) ≤ t + L by omega)
      have ht : t ≤ s t := hs.id_le t
      have hi : t + i ≤ s (t + i) := hs.id_le _
      dsimp only at he h₁ h₂
      omega
    simp [ha, he]
  · have hu : ((s t - t : ℕ) : ℝ) + 1 ≤ ((s (t + L) - (t + L) : ℕ) : ℝ) := by
      exact_mod_cast hl
    apply le_trans (b := (1 : ℝ)) _ (by linarith)
    split_ifs <;> norm_num

/-- At a common cutoff, at most one start per deletion is reindexed across the
boundary, and each internal deletion can disturb at most L windows. -/
theorem word_error {s : ℕ → ℕ} (hs : StrictMono s) (d : ℕ → ℕ)
    {L : ℕ} (w : Fin L → ℕ) (n : ℕ) :
    |(wordCount (d ∘ s) w n : ℝ) - wordCount d w n| ≤
      (L + 1 : ℝ) * ((s (n + L) - (n + L) : ℕ) : ℝ) := by
  let g (t : ℕ) : ℝ := ((s t - t : ℕ) : ℝ)
  let f (t : ℕ) : ℝ := if ∀ i, d (t + (i : Fin L)) = w i then 1 else 0
  have h := sample_gap hs f (fun i ↦ by unfold f; split <;> simp) n
  have hg : Monotone g := fun _ _ h ↦ Nat.cast_le.mpr (drift_mono hs h)
  have htel : ∑ t ∈ range n, (g (t + L) - g t) ≤ L * g (n + L) := by
    have he := (sum_range_add g L n).symm.trans
      (by rw [Nat.add_comm L n, sum_range_add g n L])
    have hb := sum_le_sum (s := range L) (f := fun i ↦ g (n + i)) (g := fun _ ↦ g (n + L))
      fun i hi ↦ hg (Nat.add_le_add_left (mem_range.mp hi).le n)
    have hl : 0 ≤ ∑ t ∈ range L, g t := sum_nonneg fun i _ ↦ Nat.cast_nonneg _
    rw [sum_const, card_range, nsmul_eq_mul] at hb
    rw [sum_sub_distrib]
    simp_rw [Nat.add_comm L] at he
    linarith
  have hh : |(wordCount (d ∘ s) w n : ℝ) - ∑ i ∈ range n, f (s i)| ≤ L * g (n + L) := by
    rw [wordCount, ← sum_boole, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun t _ ↦ hit_error hs d w t).trans htel)
  have hb : |(∑ i ∈ range n, f (s i)) - wordCount d w n| ≤ g (n + L) := by
    rw [wordCount, ← sum_boole]
    exact h.trans (hg (Nat.le_add_right n L))
  rw [add_mul, one_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hh hb)


theorem frequency_error {s : ℕ → ℕ} (hs : Sparse s) (d : ℕ → ℕ)
    {L : ℕ} (w : Fin L → ℕ) :
    Tendsto (fun n ↦ frequency (d ∘ s) w n - frequency d w n) atTop (𝓝 0) := by
  have ht := ((hs.2.comp (tendsto_add_atTop_nat L)).mul
    ((tendsto_const_div_atTop_nhds_zero_nat (L : ℝ)).const_add 1)).const_mul (L + 1 : ℝ)
  rw [zero_mul, mul_zero] at ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with n hn hu
  apply lt_of_le_of_lt _ hu
  dsimp only [frequency, Function.comp_def]
  rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  apply le_trans (div_le_div_of_nonneg_right (word_error hs.1 d w n) (by positivity))
  rw [Nat.cast_add]
  apply le_of_eq
  field_simp

theorem along {s : ℕ → ℕ} (hs : Sparse s) (d : ℕ → ℕ)
    {L : ℕ} (w : Fin L → ℕ) {t : ℕ → ℕ} (ht : StrictMono t) (x : ℝ) :
    Tendsto (frequency (d ∘ s) w ∘ t) atTop (𝓝 x) ↔
      Tendsto (frequency d w ∘ t) atTop (𝓝 x) := by
  have he := (frequency_error hs d w).comp ht.tendsto_atTop
  exact ⟨fun h ↦ by simpa [Function.comp_def] using h.sub he,
    fun h ↦ by simpa [Function.comp_def] using he.add h⟩

theorem normal_iff {s : ℕ → ℕ} (hs : Sparse s) (d : ℕ → ℕ) (b : ℕ) :
    IsNormalSeq b (d ∘ s) ↔ IsNormalSeq b d := by
  exact forall_congr' fun L ↦ forall_congr' fun w ↦
    imp_congr_right fun _ ↦ along hs d w strictMono_id _

/-- Every fixed word has exactly the same subsequential frequency limits after
deleting a zero-density set of positions. -/
theorem transferLaw_proof : transferLaw :=
  fun d _ hs ↦ ⟨fun _ w ↦ ⟨frequency_error hs d w, fun _ ht ↦ along hs d w ht⟩,
    normal_iff hs d⟩

end RokickiConstant.SparseDeletion
