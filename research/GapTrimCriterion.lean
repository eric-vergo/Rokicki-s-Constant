/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapTrimCriterionTargets
import research.GapRawTrimTargets
import research.GapRawStride
import research.GapWordTrim

/-! # Removing the phase tag costs at most the number of phases -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

noncomputable def taggedRetainedSquares (N d h : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ w ∈ I.image (taggedWord N d h),
    ((I.filter fun i ↦ taggedWord N d h i = w).card:ℝ)^2

theorem raw_le_tagged (N d h : ℕ) (I : Finset ℕ) :
    rawSquares (rankDepth N) d h I ≤ rankPeriod N * taggedRetainedSquares N d h I := by
  let Y := signatureWord (rankDepth N) d h
  let T := taggedWord N d h
  let S := I.image T
  let n t := ((I.filter fun i ↦ T i = t).card:ℝ)
  have hm : ∀ t ∈ S, t.2 ∈ I.image Y := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_image_of_mem _ hi
  change ∑ w ∈ I.image Y, ((I.filter fun i ↦ Y i = w).card:ℝ)^2 ≤
    rankPeriod N * ∑ t ∈ S, n t^2
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) hm, mul_sum]
  refine sum_le_sum fun w _ ↦ ?_
  let J := S.filter fun t ↦ t.2 = w
  have hj : J.card ≤ rankPeriod N := by
    rw [← card_range (n := rankPeriod N)]
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact mem_range.mpr (Nat.mod_lt _ (rankPeriod_pos N))
    · intro a ha b hb he
      exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  let D := I.filter fun i ↦ Y i = w
  have hd : ∀ i ∈ D, T i ∈ J := fun i hi ↦ mem_filter.mpr
    ⟨mem_image_of_mem T (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hu : (D.card:ℝ) ≤ ∑ t ∈ J, n t := by
    rw [card_eq_sum_card_fiberwise hd,Nat.cast_sum]
    exact sum_le_sum fun _ _ ↦ Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  exact (pow_le_pow_left₀ (by positivity) hu 2).trans
    ((sq_sum_le_card_mul_sum_sq (s := J) (f := n)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sum_nonneg fun _ _ ↦ sq_nonneg _)))

theorem rawTrimLaw_proof : rawTrimLaw := by
  intro d h hd s hs ε he
  filter_upwards [wordTrimLaw_proof d h hd s hs ε he,eventually_gt_atTop 1] with N hN hn
  obtain ⟨I,hi,hc,hm⟩ := hN
  refine ⟨I,hi,hc,?_⟩
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  rw [mul_assoc] at hm
  exact (mul_le_mul_of_nonneg_left (raw_le_tagged N d h I) (by positivity)).trans hm

theorem raw_of_trimmed (h : trimmedStrideInput) : rawStrideInput := by
  intro ε he c hc hc'
  obtain ⟨b,hb,hw⟩ := h ε he
  refine hw.mono fun k hk ↦ (hk.and_eventually
    (rankDepth_bound.and (eventually_gt_atTop 1))).mono ?_
  rintro N ⟨⟨I,hi,hcst,hM⟩,hL,hn⟩
  refine ⟨rankDepth N,hL,I,hi,hcst,?_⟩
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  rw [mul_assoc] at hM
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hc'.trans hb).le hx.le) (k+1)) (raw_le_tagged N 2 k I)
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (by have := hc.trans (hc'.trans hb); positivity)).trans hM

theorem trimmedStrideCriterion_proof : trimmedStrideCriterion :=
  fun h ↦ rawStrideCriterion_proof (raw_of_trimmed h)

end RokickiConstant.GapCarry
