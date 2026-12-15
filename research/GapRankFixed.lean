/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankWheelLimit
import research.GapRankMoment

/-! # The phase overhead cancels for the consecutive obstruction -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem tagged_support {N d h : ℕ} {I : Finset ℕ} :
    (I.image (taggedWord N d h)).card ≤
      rankPeriod N * (I.image (signatureWord (rankDepth N) d h)).card := by
  rw [← card_range (n := rankPeriod N),← card_product]
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (rankPeriod_pos _)),mem_image_of_mem _ hi⟩

theorem consecutiveMomentLaw_proof : consecutiveMomentLaw := by
  intro c B hc hb
  obtain ⟨C,hC,hs⟩ := wheelWordUniform_proof (1/2) c (by norm_num) hc
  have hv := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)).const_mul_atTop hc
  filter_upwards [hv.eventually_gt_atTop (4*B*C),eventually_gt_atTop 0] with h hh hp
  change 4*B*C < c*4^h at hh
  filter_upwards [hs,eventually_ge_atTop (4*h),eventually_gt_atTop 1] with N hu hn hn'
  have ha : 4*(h:ℝ) ≤ N := by exact_mod_cast hn
  obtain ⟨I,hi,he,hm,hS⟩ := hu h hp (by omega) (by linarith)
  have ht : I ⊆ Ico N (2*N-1*h) := by
    intro i hx
    exact mem_Ico.mpr ⟨(mem_Ico.mp (hi hx)).1,by have := he i hx; omega⟩
  have hw := tagged_mass ht
  have hz := Nat.cast_le (α := ℝ) |>.mpr (tagged_support (N := N) (d := 1) (h := h) (I := I))
  rw [Nat.cast_mul] at hz
  have hm' : (N:ℝ)^2 ≤ 4 * ((rankPeriod N:ℝ) * (C*log N*(c*log N/4)^h) * taggedSquares N 1 h) :=
    (show (N:ℝ)^2 ≤ 4*(I.card:ℝ)^2 by nlinarith).trans (mul_le_mul_of_nonneg_left
      (hw.trans (mul_le_mul_of_nonneg_right
        (hz.trans (mul_le_mul_of_nonneg_left hS (by positivity)))
        (show 0 ≤ taggedSquares N 1 h from sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (by norm_num))
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn')
  have hc' : 0 < c*(4:ℝ)^h := by positivity
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*C by positivity)
  refine lt_of_lt_of_le ?_ ((mul_le_mul_of_nonneg_left hm' hc'.le).trans_eq ?_)
  · linarith only [mul_lt_mul_of_pos_right hh (show 0 < (N:ℝ)^2 by positivity)]
  · rw [div_pow,pow_succ (c*log N)]
    field_simp

end RokickiConstant.GapCarry
