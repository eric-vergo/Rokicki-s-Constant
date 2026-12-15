/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropyTargets

/-! # Empirical entropy estimates from occupied bins -/

open Finset Real
namespace RokickiConstant.GapCarry

theorem freq_pos {N : ℕ} {Y : ℕ → ℕ} {j : ℕ} (hj : j ∈ (Ico N (2*N)).image Y) :
    0 < (shellFrequency N Y j:ℝ) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)

theorem freq_le (N : ℕ) (Y : ℕ → ℕ) (j : ℕ) : (shellFrequency N Y j:ℝ) ≤ N := by
  exact Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ico]; omega))

theorem freq_sum (N : ℕ) (Y : ℕ → ℕ) :
    ∑ j ∈ (Ico N (2*N)).image Y, (shellFrequency N Y j:ℝ) = N := by
  rw [← Nat.cast_sum]
  unfold shellFrequency
  rw [← card_eq_sum_card_image,Nat.card_Ico,show 2*N-N=N by omega]

theorem freq_weight (N : ℕ) (Y : ℕ → ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ (Ico N (2*N)).image Y, shellFrequency N Y j * f j =
      ∑ i ∈ Ico N (2*N), f (Y i) := by
  rw [← sum_fiberwise_of_maps_to (g := Y) (t := (Ico N (2*N)).image Y)
    (fun _ hi ↦ mem_image_of_mem _ hi)]
  refine sum_congr rfl fun j _ ↦ ?_
  symm
  refine (sum_congr rfl (fun i hi ↦ congrArg f (mem_filter.mp hi).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,shellFrequency]

/-- A finite comparison with any positive reference weights of total mass at most one. -/
theorem entropy_le_cross {N : ℕ} (hn : 0 < N) (Y : ℕ → ℕ) (q : ℕ → ℝ)
    (hq : ∀ j, 0 < q j) (hm : ∑ j ∈ (Ico N (2*N)).image Y, q j ≤ 1) :
    shellEntropy N Y ≤ (∑ i ∈ Ico N (2*N), - log (q (Y i))) / N := by
  let S := (Ico N (2*N)).image Y
  have ha (j : ℕ) (hj : j ∈ S) :
      shellFrequency N Y j * log ((N:ℝ)/shellFrequency N Y j) ≤
        shellFrequency N Y j * (- log (q j)) + (N*q j - shellFrequency N Y j) := by
    have hf := freq_pos hj
    have hp := hq j
    have hb : 0 < (N:ℝ) / shellFrequency N Y j := by positivity
    have hs := log_le_sub_one_of_pos (mul_pos hb hp)
    rw [log_mul hb.ne' hp.ne'] at hs
    have ht := mul_le_mul_of_nonneg_left hs hf.le
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hf.ne'] at ht
    linarith
  unfold shellEntropy
  refine div_le_div_of_nonneg_right ((sum_le_sum ha).trans ?_) (by positivity)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum]
  unfold S
  rw [freq_sum,freq_weight N Y (fun j ↦ -log (q j))]
  exact add_le_of_nonpos_right (sub_nonpos.mpr (mul_le_of_le_one_right (by positivity) hm))

end RokickiConstant.GapCarry
