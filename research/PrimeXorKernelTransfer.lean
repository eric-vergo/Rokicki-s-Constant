/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorKernelBuckets
import research.PrimeXorRank

/-! # Equivalence of positive integrable kernels on bounded nonnegative pair statistics -/

open Finset Filter Topology MeasureTheory
namespace RokickiConstant.PrimeXor
namespace Kernel

noncomputable def expWeight (t : ℝ) : ℝ := (1/2:ℝ)^⌈t⌉₊

theorem exp_eq (N m n : ℕ) : expWeight (distance N m n) = weight N m n := by
  have h : ⌈distance N m n⌉₊ = band (depth N) m n := by
    apply le_antisymm
    · rw [Nat.ceil_le,distance_le,← band_le (show 0 < depth N from Nat.succ_pos _)]
    rw [band_le (show 0 < depth N from Nat.succ_pos _),← distance_le]
    exact Nat.le_ceil _
  rw [expWeight,h,weight]

theorem exp_admissible : admissible expWeight := by
  refine ⟨fun x _ y _ h ↦ ?_,fun t _ ↦ ?_⟩
  · exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (Nat.ceil_mono h)
  unfold expWeight
  positivity

theorem exp_sum : Summable (fun i : ℕ ↦ expWeight i) := by
  simpa [expWeight] using summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

noncomputable def energy (w : ℝ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, ∑ m ∈ range n, w (distance N m n) * F N m n) / N

variable {w v : ℝ → ℝ} {F : ℕ → ℕ → ℕ → ℝ}

private theorem bucket_le (t : ℝ) (ht : 0 ≤ t) (K : ℕ) (hk : 2*(K:ℝ) ≤ t) :
    ((⌊t/2⌋₊ + K : ℕ) : ℝ) ≤ t := by
  rw [Nat.cast_add]
  linarith [Nat.floor_le (by positivity : 0 ≤ t/2)]

private theorem tail (hv : admissible v) (hs : Summable (fun i : ℕ ↦ v i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ K : ℕ,
      (∑ n ∈ range N, ∑ m ∈ range n, v ((⌊distance N m n/2⌋₊ + K : ℕ) : ℝ)) ≤
        C*N*∑' i : ℕ, v ((i+K : ℕ) : ℝ) := by
  obtain ⟨C,hc,hu⟩ := bucketLaw_proof
  refine ⟨C,hc,?_⟩
  filter_upwards [hu] with N hN K
  apply hN (fun i ↦ v ((i+K : ℕ) : ℝ))
  · intro i j hij
    exact hv.1 (Set.mem_Ici.mpr (Nat.cast_nonneg (i+K))) (Set.mem_Ici.mpr (Nat.cast_nonneg (j+K)))
      (Nat.cast_le.mpr (Nat.add_le_add_right hij K))
  · exact fun i ↦ (hv.2 _ (Nat.cast_nonneg _)).le
  exact (summable_nat_add_iff K).mpr hs

theorem mass (hv : admissible v) (hs : Summable (fun i : ℕ ↦ v i)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range N, ∑ m ∈ range n, v (distance N m n)) ≤ A*N := by
  obtain ⟨C,hc,hu⟩ := tail hv hs
  refine ⟨C*∑' i : ℕ, v i,mul_nonneg hc.le
    (tsum_nonneg fun i ↦ (hv.2 _ (Nat.cast_nonneg _)).le),?_⟩
  filter_upwards [hu] with N hN
  refine le_trans ?_ ((hN 0).trans_eq (by simp [mul_right_comm]))
  apply sum_le_sum
  intro n _
  apply sum_le_sum
  intro m _
  have hh := distance_nonneg N m n
  exact hv.1 (Set.mem_Ici.mpr (Nat.cast_nonneg _)) hh (bucket_le _ hh 0 (by simpa))

private theorem point (hw : admissible w) (hv : admissible v) (K : ℕ)
    (t y : ℝ) (ht : 0 ≤ t) (hy : 0 ≤ y) (hu : y ≤ 1) :
    v t * y ≤ v 0 / w (2*K) * (w t * y) + v ((⌊t/2⌋₊ + K : ℕ) : ℝ) := by
  have hp := hw.2 (2*K) (by positivity)
  have hv0 := hv.2 0 le_rfl
  rcases le_total t (2*K) with h|h
  · refine le_add_of_le_of_nonneg ?_ (hv.2 _ (Nat.cast_nonneg _)).le
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hy
    refine (hv.1 (show 0 ≤ (0:ℝ) from le_rfl) ht ht).trans ?_
    exact le_trans (le_of_eq (div_mul_cancel₀ _ hp.ne').symm)
      (mul_le_mul_of_nonneg_left (hw.1 ht (show (0:ℝ) ≤ 2*K by positivity) h) (by positivity))
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity)
    (mul_nonneg (hw.2 t ht).le hy)) ?_
  exact (mul_le_of_le_one_right (hv.2 t ht).le hu).trans
    (hv.1 (Set.mem_Ici.mpr (Nat.cast_nonneg _)) ht (bucket_le t ht K h))

theorem transfer (hw : admissible w) (hv : admissible v) (hs : Summable (fun i : ℕ ↦ v i))
    (hf : ∀ N m n, 0 ≤ F N m n) (hu : ∀ N m n, F N m n ≤ 1)
    (h : Tendsto (energy w F) atTop (𝓝 0)) : Tendsto (energy v F) atTop (𝓝 0) := by
  obtain ⟨C,hc,ht⟩ := tail hv hs
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/2 := by positivity
  have hl := (tendsto_sum_nat_add (fun i : ℕ ↦ v i)).const_mul C
  rw [mul_zero] at hl
  obtain ⟨K,hK⟩ := (hl.eventually (gt_mem_nhds hp)).exists
  let A := v 0 / w (2*K)
  have hl' := h.const_mul A
  rw [mul_zero] at hl'
  filter_upwards [ht,eventually_gt_atTop 0,hl'.eventually (gt_mem_nhds hp)] with N htN hn ha
  have nn : 0 ≤ energy v F N := div_nonneg (sum_nonneg fun n _ ↦ sum_nonneg fun m _ ↦
    mul_nonneg (hv.2 _ (distance_nonneg _ _ _)).le (hf _ _ _)) (by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  refine lt_of_le_of_lt ?_ ((add_lt_add ha hK).trans_eq (add_halves ε))
  rw [energy,energy]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun n _ ↦ sum_le_sum fun m _ ↦
    point hw hv K _ _ (distance_nonneg N m n) (hf N m n) (hu N m n)) (Nat.cast_nonneg N)).trans ?_
  simp only [sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right (htN K)
    (Nat.cast_nonneg N)).trans_eq (by field_simp))

end Kernel
end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.Kernel.transfer
