/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPacketThin
import research.GapCarry

/-! # Two nearby visits to a moving interval of gap tails -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem card_of_close {S : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ a ∈ S, ∀ b ∈ S, (a:ℝ) - b ≤ x) : (S.card:ℝ) ≤ x + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  have hu := S.max'_mem hs
  have hl := S.min'_mem hs
  have hc : S.card ≤ S.max' hs + 1 - S.min' hs := by
    rw [← Nat.card_Icc]
    exact card_le_card fun a ha ↦ mem_Icc.mpr ⟨S.min'_le a ha,S.le_max' a ha⟩
  have hd : S.card + S.min' hs ≤ S.max' hs + 1 :=
    (Nat.le_sub_iff_add_le (Nat.le_succ_of_le (S.min'_le _ hu))).mp hc
  have he : (S.card : ℝ) + S.min' hs ≤ S.max' hs + (1:ℝ) := by exact_mod_cast hd
  linarith [h _ hu _ hl]

private theorem numerator_diff {i j h : ℕ} {t r : ℝ}
    (hi : |gapTail i - t| ≤ r) (hi' : |gapTail (i+h) - t| ≤ r)
    (hj : |gapTail j - t| ≤ r) (hj' : |gapTail (j+h) - t| ≤ r) :
    (blockNumerator i h:ℝ) - blockNumerator j h ≤ 2*(2^h+1)*r := by
  have h1 := sub_le_sub (abs_le.mp hi).2 (abs_le.mp hj).1
  linarith only [blockNumerator_add_gapTail i h, blockNumerator_add_gapTail j h,
    mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2^h),
    (abs_le.mp hi').1, (abs_le.mp hj').2]

/-- Count pairs in an arbitrary subset of the shell, uniformly in its center. -/
theorem thin_pairs {h : ℕ} (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, ∀ I ⊆ Ico N (2*N),
      (∀ i ∈ I, |gapTail i - t| ≤ δ * log N) →
      ((I.filter fun i ↦ i+h ∈ I).card:ℝ) ≤ ε*N := by
  obtain ⟨c,hc,hs⟩ := thinPacketLaw_proof h hh ε hε
  let δ := c/(4*(2^h+1))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  filter_upwards [hs,ht.eventually_ge_atTop 2,eventually_gt_atTop 1] with N hs' hl hn t I hi hb
  change 2 ≤ c*log N at hl
  have hy : 0 < log N := log_pos (by exact_mod_cast hn)
  let J := I.filter fun i ↦ i+h ∈ I
  let S := J.image fun i ↦ blockNumerator i h
  have hu : (S.card:ℝ) ≤ 2*(2^h+1)*(δ * log N)+1 := by
    apply card_of_close (by positivity)
    intro a ha b he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact numerator_diff (hb _ (mem_filter.mp hi).1) (hb _ (mem_filter.mp hi).2)
      (hb _ (mem_filter.mp hj).1) (hb _ (mem_filter.mp hj).2)
  have hm : 2*(2^h+1)*(δ * log N) = c*log N/2 := by unfold δ; field_simp; norm_num
  have hh' : J ⊆ (Ico N (2*N)).filter fun i ↦ blockNumerator i h ∈ S :=
    fun i he ↦ mem_filter.mpr ⟨hi (mem_filter.mp he).1, mem_image_of_mem _ he⟩
  exact le_trans (Nat.cast_le.mpr (card_le_card hh')) (hs' S (by linarith))

end RokickiConstant.GapCarry
