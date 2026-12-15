/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordShannon

/-! # Transferring a second-moment bound to the Shannon test -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem sampleCost_lower_of_moment {α : Type} [DecidableEq α] (Y : ℕ → α)
    {I : Finset ℕ} (hi : I.Nonempty) {U : ℝ} (hu : 0 < U)
    (hm : U * (∑ w ∈ I.image Y, ((I.filter fun i ↦ Y i = w).card:ℝ)^2) ≤ (I.card:ℝ)^2) :
    I.card * log U ≤ sampleCost I Y := by
  let m (i : ℕ) := ((I.filter fun j ↦ Y j = Y i).card:ℝ)
  have hp : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
  have hc : ∑ i ∈ I, m i = ∑ w ∈ I.image Y, ((I.filter fun i ↦ Y i = w).card:ℝ)^2 := by
    rw [← sum_fiberwise_of_maps_to (s := I) (g := Y) (t := I.image Y)
      (fun _ hi ↦ mem_image_of_mem _ hi)]
    refine sum_congr rfl fun j _ ↦ ?_
    have he (i) (hi : i ∈ I.filter fun i ↦ Y i = j) :
        m i = ((I.filter fun n ↦ Y n = j).card:ℝ) := by
      unfold m
      rw [(mem_filter.mp hi).2]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,sq]
  have ht (i : ℕ) (h : i ∈ I) :
      log U ≤ log ((I.card:ℝ)/m i) + (U*m i/I.card-1) := by
    have hn : 0 < m i := Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨h,rfl⟩⟩)
    have hv := log_le_sub_one_of_pos (show 0 < U*m i/I.card by positivity)
    rw [log_div (by positivity) hp.ne',log_mul hu.ne' hn.ne'] at hv
    rw [log_div hp.ne' hn.ne']
    linarith
  have hh := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,hc,
    sum_const,nsmul_eq_mul,mul_one] at hh
  rw [sq] at hm
  exact hh.trans (add_le_of_nonpos_right (sub_nonpos.mpr ((div_le_iff₀ hp).mpr hm)))

theorem shannonOfRaw_proof : shannonOfRaw := by
  intro hm ε he H
  let c := exp (1-ε/2)/2
  let r := exp (-(ε/6))
  have hc : 0 < c := by unfold c; positivity
  have hr : 0 < r := exp_pos _
  have hc' : c < exp 1/2 := div_lt_div_of_pos_right (exp_lt_exp.mpr (by linarith)) (by norm_num)
  have hr' : 0 < 1-r := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  obtain ⟨h,hh,hh'⟩ := ((hm _ hr' c hc hc').and_eventually (eventually_ge_atTop H)).exists
  refine (hh.and_eventually (eventually_gt_atTop 1)).mono ?_
  rintro N ⟨⟨L,hL,I,hi,hu,hv⟩,hn⟩
  have hp : 0 < (N:ℝ) := by positivity
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have h₀ : r*N ≤ I.card := by linarith only [hu]
  have h₁ := (mul_pos hr hp).trans_le h₀
  have hi' : I.Nonempty := card_pos.mp (Nat.cast_pos.mp h₁)
  refine ⟨L,2,h,hL,by decide,hh',I,hi,hi',?_⟩
  let U := r^2*(c*log N)^(h+1)
  have h₂ : U*rawSquares L 2 h I ≤ (I.card:ℝ)^2 := by
    unfold U
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h₀ _)
  refine le_trans ?_ (sampleCost_lower_of_moment (signatureWord L 2 h) hi'
    (by unfold U; positivity) h₂)
  rw [mul_comm _ (I.card:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h₁.le
  have h₃ := log_le_log (mul_pos hr hp) h₀
  rw [log_mul hr.ne' hp.ne'] at h₃
  have h₄ : log r = -(ε/6) := log_exp _
  have h₅ : log c = (1-ε/2)-log 2 := by unfold c; rw [log_div (by positivity)
    (by norm_num),log_exp]
  unfold U
  rw [log_mul (by positivity : 0 < r^2).ne' (by positivity : 0 < (c*log N)^(h+1)).ne',
    log_pow,log_pow,log_mul hc.ne' hx.ne',h₄,h₅,log_div (by positivity) (by positivity),
    log_mul hp.ne' hx.ne', log_mul (by norm_num) h₁.ne']
  rw [h₄] at h₃
  push_cast
  linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) h) he.le,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (h:ℝ)+1 by positivity)]

end RokickiConstant.GapCarry
