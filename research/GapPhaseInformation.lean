/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropyPhaseTargets
import research.GapEntropyFinite

/-! # Information decreases under conditioning on a residue class -/

open Finset Real
namespace RokickiConstant.GapCarry

private theorem class_le {N : ℕ} (hn : 0 < N) {I : Finset ℕ} (hi : I ⊆ Ico N (2*N))
    (Y : ℕ → ℕ) :
    classInformation I Y ≤ ∑ i ∈ I, log ((N:ℝ) / shellFrequency N Y (Y i)) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp [classInformation]
  let f (j : ℕ) := ((I.filter fun i ↦ Y i = j).card:ℝ)
  let g (j : ℕ) := (shellFrequency N Y j:ℝ)
  let S := I.image Y
  have hp : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hI)
  have hs : S ⊆ (Ico N (2*N)).image Y := image_mono Y hi
  have hb (j) (hj : j ∈ S) :
      f j * log (I.card/f j) ≤ f j * log (N/g j) + (I.card/N*g j - f j) := by
    have hf : 0 < f j := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
    have hg : 0 < g j := freq_pos (hs hj)
    have hm := log_le_sub_one_of_pos
      (show 0 < (I.card/f j)/(N/g j) by positivity)
    rw [log_div (by positivity) (by positivity)] at hm
    have ha := mul_le_mul_of_nonneg_left hm hf.le
    rw [mul_sub,mul_sub,show f j*((I.card/f j)/(N/g j)) = I.card/N*g j by field_simp] at ha
    linarith
  have h₁ : ∑ j ∈ S, f j = I.card := by
    unfold f S
    rw [← Nat.cast_sum,← card_eq_sum_card_image]
  have h₂ : ∑ j ∈ S, g j ≤ N :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Nat.cast_nonneg _)).trans_eq (freq_sum N Y)
  have h₃ : ∑ j ∈ S, (I.card/(N:ℝ)*g j-f j) ≤ 0 := by
    rw [sum_sub_distrib,← mul_sum,h₁]
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ I.card/(N:ℝ))).trans_eq
      (div_mul_cancel₀ _ (by positivity)))
  have he (F : ℕ → ℝ) : ∑ i ∈ I, F (Y i) = ∑ j ∈ S, f j * F j := by
    rw [← sum_fiberwise_of_maps_to (g := Y) (t := S) (fun _ hi ↦ mem_image_of_mem _ hi)]
    refine sum_congr rfl fun j _ ↦ ?_
    refine (sum_congr rfl (fun i hi ↦ congrArg F (mem_filter.mp hi).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
  change ∑ i ∈ I, log (I.card/f (Y i)) ≤ ∑ i ∈ I, log (N/g (Y i))
  rw [he (fun j ↦ log (I.card/f j)),he (fun j ↦ log (N/g j))]
  have hm := sum_le_sum hb
  rw [sum_add_distrib] at hm
  exact hm.trans (add_le_of_nonpos_right h₃)

theorem phaseEntropy_le {N t : ℕ} (hn : 0 < N) (ht : 0 < t) (Y : ℕ → ℕ) :
    phaseEntropy N t Y ≤ shellEntropy N Y := by
  unfold phaseEntropy shellEntropy
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [freq_weight N Y (fun j ↦ log ((N:ℝ)/shellFrequency N Y j)),
    ← sum_fiberwise_of_maps_to (s := Ico N (2*N)) (g := fun i ↦ i%t) (t := range t)
      (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ ht))]
  exact sum_le_sum fun r _ ↦ class_le hn (filter_subset (fun i ↦ i%t = r) _) Y

/-- If the phase determines the parity, discarding that bit loses no conditional information. -/
theorem phaseEntropy_halve (N t : ℕ) (Y : ℕ → ℕ)
    (h : ∀ i ≥ N, ∀ j ≥ N, i%t = j%t → Y i%2 = Y j%2) :
    phaseEntropy N t Y = phaseEntropy N t (fun i ↦ Y i / 2) := by
  unfold phaseEntropy classInformation
  congr 1
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi,hr⟩ := mem_filter.mp hi
  congr 4
  refine filter_congr fun j hj ↦ ?_
  obtain ⟨hj,hs⟩ := mem_filter.mp hj
  have := h i (mem_Ico.mp hi).1 j (mem_Ico.mp hj).1 (hr.trans hs.symm)
  dsimp only
  omega

end RokickiConstant.GapCarry
