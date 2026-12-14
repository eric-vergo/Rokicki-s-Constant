/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareSampleTargets
import RokickiConstantPNT.DigitDensity
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Sparse deletion preserves the prime digit mean and binary normality -/

open Filter Topology MeasureTheory Finset
namespace RokickiConstant.EvenSquares

private theorem single_frequency {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) (n : ℕ) :
    SparseDeletion.frequency d (fun _ : Fin 1 ↦ 1) n =
      (∑ i ∈ range n, (d i : ℝ)) / n := by
  rw [SparseDeletion.frequency, wordCount, ← sum_boole]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd i) with h | h <;> simp [h]

theorem sparse_mean {s : ℕ → ℕ} (hs : SparseDeletion.Sparse s) :
    Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, (Real.rokickiDigit (s i) : ℝ)) / N)
      atTop (𝓝 (1 / 2)) := by
  have ht := (SparseDeletion.along hs Real.rokickiDigit (fun _ : Fin 1 ↦ 1) strictMono_id
    (1 / 2)).mpr (by
      simpa only [Function.comp_def, id_eq, single_frequency Real.rokickiDigit_le_one]
        using PNT.tendsto_rokickiDigit_mean)
  have hd (i) : (Real.rokickiDigit ∘ s) i ≤ 1 := Real.rokickiDigit_le_one _
  simpa only [Function.comp_id, show SparseDeletion.frequency (Real.rokickiDigit ∘ s)
    (fun _ : Fin 1 ↦ 1) = _ from funext (single_frequency hd), Function.comp_apply] using ht

private theorem no_constant_tail {s : ℕ → ℕ} (hs : SparseDeletion.Sparse s) {n c : ℕ}
    (h : ∀ k, Real.rokickiDigit (s (n + k)) = c) : False := by
  have hl : Tendsto (fun i ↦ (Real.rokickiDigit (s i) : ℝ)) atTop (𝓝 (c : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [h]
  have he := tendsto_nhds_unique (sparse_mean hs) (by simpa only [inv_mul_eq_div] using hl.cesaro :
    Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, (Real.rokickiDigit (s i) : ℝ)) / N)
      atTop (𝓝 (c : ℝ)))
  have ht := Real.rokickiDigit_le_one (s (n + 0))
  rw [h] at ht
  interval_cases c <;> norm_num at he

theorem sparse_tail {s : ℕ → ℕ} (hs : SparseDeletion.Sparse s) (n : ℕ) :
    binaryTail (Real.rokickiDigit ∘ s) n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hd (i) : (Real.rokickiDigit ∘ s) i ≤ 1 := Real.rokickiDigit_le_one _
  obtain ⟨hl, hu⟩ := binaryTail_mem_Icc hd n
  exact ⟨hl.lt_of_ne fun he ↦ no_constant_tail hs ((binaryTail_eq_zero_iff hd).mp he.symm),
    hu.lt_of_ne fun he ↦ no_constant_tail hs ((binaryTail_eq_one_iff hd).mp he)⟩

theorem sparse_normal {x : ℝ} (h : SparseDeletion.primeSample x) :
    x.IsNormal 2 ↔ Real.rokickiConstant.IsNormal 2 := by
  obtain ⟨s, hs, rfl⟩ := h
  have hd (k : ℕ) : (Real.rokickiDigit ∘ s) k ≤ 1 := Real.rokickiDigit_le_one _
  rw [Real.isNormal_rokickiConstant_iff_isNormalSeq, ← SparseDeletion.normal_iff hs,
    binaryTail_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨Real.rokickiDigit ∘ s, fun k ↦ Nat.lt_succ_of_le (hd k),
    by simp, h⟩⟩
  exact (isUniformlyDistributedModOne_two_pow_mul_tsum_iff hd (fun k ↦ (sparse_tail hs k).2)).mp
    h.isUniformlyDistributedModOne_two_pow_mul

/-- Neither irrationality of the samples nor a no-atoms condition is required. -/
theorem normalityLaw_proof : normalityLaw :=
  ⟨fun _ hs ↦ ⟨sparse_mean hs, sparse_tail hs⟩, fun _ ↦ sparse_normal,
    ae_primeSample.mono fun _ ↦ sparse_normal⟩

end RokickiConstant.EvenSquares
