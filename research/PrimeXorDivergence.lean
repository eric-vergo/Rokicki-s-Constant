/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorZeroBand
import research.PrimeXorSparseBlocks

/-! # Failure of nonintegrable weights even after filtering signs -/

open Filter Topology Finset MeasureTheory
namespace RokickiConstant.PrimeXor
open MarkedMoments GapWords DampedRace Kernel

namespace Divergence

theorem energy_lower {w : ℝ → ℝ} {S : Set ℕ} {x : ℕ → Bit} {q j K : ℕ}
    (hw : admissible w) (hj : 8 ≤ j) (hq : 0 < q) (hs : 4*q ∈ S)
    (hg : oddPrime (j*K) ≤ 32*(j*K)*depth (j*K))
    (hl : q ≤ depth (j*K)) (hh : 2*depth (j*K) ≤ K)
    (hz : ∀ n ∈ Ico (j*K-4*K) (j*K), x n = 0) :
    (1/4:ℝ)^q / (2*j) * (sampled w j K - sampled w j (q+1)) ≤
      energy w (statistic S x) (j*K) := by
  let f (d : ℕ) := w (((64*j*d : ℕ) : ℝ))
  have hpos : 0 < j := by omega
  have hk : q ≤ K := by omega
  have hsum : sampled w j K - sampled w j (q+1) ≤ ∑ k ∈ Ico q K, f (k+1) := by
    rw [sum_Ico_add' f q K 1,sum_Ico_eq_sub _ (by omega : q+1 ≤ K+1)]
    refine sub_le_sub ?_ le_rfl
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _))
      fun _ _ _ ↦ (hw.2 _ (Nat.cast_nonneg _)).le
  rw [energy,by_rank,sum_div]
  refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) ?_
  rw [mul_sum]
  have hu : Ico q K ⊆ range (j*K) := fun _ h ↦ mem_range.mpr
    ((mem_Ico.mp h).2.trans_le (Nat.le_mul_of_pos_left _ hpos))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun k _ _ ↦ div_nonneg
    (sum_nonneg fun m _ ↦ mul_nonneg (hw.2 _ (distance_nonneg _ _ _)).le
      (statistic_nonneg _ _ _ _ _)) (Nat.cast_nonneg _)))
  apply sum_le_sum
  intro k h
  exact rank_lower hw hj hq hs hg hl hh hz ((mem_Ico.mp h).1.trans (Nat.le_succ k))
    (mem_Ico.mp h).2

theorem depth_small {j : ℕ} (hj : 0 < j) :
    ∀ᶠ K : ℕ in atTop, 2*depth (j*K) ≤ K := by
  have ht := (depth_ratio.comp (tendsto_samples hj)).const_mul (2*(j:ℝ))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with K h hk
  change 2*(j:ℝ)*((depth (j*K):ℝ)/((j*K:ℕ):ℝ)) < 1 at h
  rw [Nat.cast_mul] at h
  field_simp at h
  exact_mod_cast h.le

end Divergence

open Divergence

theorem zeroBlockLaw_proof : zeroBlockLaw := by
  intro w hw hi S q hq hs j hj
  have hj' : 0 < j := by omega
  obtain ⟨A,ha,hu⟩ := error_bound hw hj'
  let a := (1/4:ℝ)^q / (2*j)
  have hp : 0 < a := by unfold a; positivity
  have ht := log_steps.comp (tendsto_samples hj')
  have hf := (tendsto_const_div_atTop_nhds_zero_nat A).comp ht
  filter_upwards [hu,(tendsto_samples hj').eventually guard_le,depth_small hj',
    ht.eventually (eventually_ge_atTop q),hf.eventually (gt_mem_nhds (half_pos hp)),
    (sample_diverges hw hi hj').eventually (eventually_ge_atTop
      ((1 + a * sampled w j (q+1))/(a/2)))] with K he hg hd hl hc hK x hx
  have hb := energy_lower hw hj hq hs hg hl hd hx
  change a * _ ≤ _ at hb
  change A / (depth (j*K) : ℝ) < a/2 at hc
  have h₀ := (abs_le.mp (he S x)).1
  have h₁ := mul_le_mul_of_nonneg_right hc.le (sample_nonneg hw j K)
  have h₂ := (div_le_iff₀ (half_pos hp)).mp hK
  linarith only [hb,h₀,h₁,h₂]

theorem divergenceLaw_proof : divergenceLaw := by
  intro w hw hi S q hq hs
  let P (j K : ℕ) := ∀ x : ℕ → Bit, (∀ n ∈ Ico (j*K-4*K) (j*K), x n = 0) →
    1 ≤ physicalScore w S x (j*K)
  obtain ⟨x,hx,h⟩ := sparseBlocksLaw_proof P (zeroBlockLaw_proof w hw hi S q hq hs)
  refine ⟨x,hx,frequently_atTop.mpr ?_⟩
  intro M
  obtain ⟨j,K,_,hle,hP,h₀⟩ := h M
  exact ⟨j*K,hle,hP x h₀⟩

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.zeroBlockLaw_proof
#print axioms RokickiConstant.PrimeXor.divergenceLaw_proof
