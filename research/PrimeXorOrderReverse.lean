/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderApprox
import research.PrimeXorOrderBoundary
import research.SparseWalsh

/-! # Vanishing filtered scores force normality at a sparse set of sign orders -/

open Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open GapWords MarkedMoments DampedRace

theorem whole_nonneg (S : Set ℕ) (x : ℕ → Bit) (L m : ℕ) (I : Finset ℕ) :
    0 ≤ whole S x L m I := by unfold whole; split <;> positivity

private theorem adjacent_le {S : Set ℕ} {x : ℕ → Bit} {N r : ℕ} {J : Finset ℕ}
    (hj : J.Nonempty) (hs : J ⊆ range r) (hn : 0 < N) (hr : 0 < r) (hl : r ≤ depth N)
    (ht : 2*(J ∆ shift J 1).card ∈ S) :
    (1/4:ℝ)^r * (∑ m ∈ range (N-1), weight N m (m+1) *
      (avg (character x (J ∆ shift J 1)) (depth N) m)^2) / N ≤ wholeScore S x N := by
  rw [wholeScore,by_rank]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let g m n := weight N m n *
    ∑ s ∈ Ioc 0 (depth N), (1/4:ℝ)^s *
      ∑ I ∈ (range s).powerset with I.Nonempty,
        whole S x (depth N) m (I ∆ shift I (n-m))
  have hg m n : 0 ≤ g m n := mul_nonneg (weight_pos _ _ _).le
    (sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
      (sum_nonneg fun _ _ ↦ whole_nonneg _ _ _ _ _))
  refine le_trans ?_ (single_le_sum (f := fun k ↦ ∑ m ∈ range (N-(k+1)), g m (m+(k+1)))
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ hg _ _) (mem_range.mpr hn))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  unfold g
  rw [mul_left_comm, Nat.zero_add, Nat.add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
  refine le_trans ?_ (single_le_sum (f := fun s ↦ (1/4:ℝ)^s *
    ∑ I ∈ (range s).powerset with I.Nonempty, whole S x (depth N) m (I ∆ shift I 1))
    (fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ whole_nonneg _ _ _ _ _))
    (mem_Ioc.mpr ⟨hr,hl⟩))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (single_le_sum (f := fun I ↦ whole S x (depth N) m (I ∆ shift I 1))
    (fun _ _ ↦ whole_nonneg _ _ _ _ _) (mem_filter.mpr ⟨mem_powerset.mpr hs,hj⟩))
  rw [whole,ite_eq_left ht]
  exact le_rfl

private theorem unweight {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1)
    (h₀ : ∀ m, 0 ≤ f m) {B N : ℕ} (hb : 0 < B) (hn : 0 < N)
    (hg : oddPrime N ≤ 32*N*(Nat.log 2 N+1)) :
    (∑ m ∈ range N, f m) / N ≤
      ((∑ m ∈ range (N-1), weight N m (m+1) * f m) / N) / (1/2:ℝ)^B + 32/B + 1/N := by
  let H := width B N
  have hH : 0 < (H:ℝ) := by unfold H width; positivity
  have hw := (abs_le.mp (remove_weight f hf (K:=1) hn hb hn hg)).2
  simp only [Nat.cast_one,mul_one] at hw
  have h : (∑ m ∈ range (N-1), (overlap H m (m+1) : ℝ) * f m) / (H * (N:ℝ)) ≤
      ((∑ m ∈ range (N-1), weight N m (m+1) * f m) / N) / (1/2:ℝ)^B := by
    rw [le_div_iff₀ (by positivity),mul_comm,← mul_div_assoc,
      ← mul_div_mul_left _ (N:ℝ) hH.ne',mul_sum,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro m _
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (h₀ _)
    by_cases hu : oddPrime (m+1) - oddPrime m ≤ H
    · rw [mul_comm (H:ℝ)]
      exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((band_le (depth_pos N)).mpr hu)) (Nat.cast_le.mpr (Nat.sub_le _ _))
        (by positivity) (weight_pos _ _ _).le
    · rw [overlap,Nat.sub_eq_zero_of_le (le_of_not_ge hu),Nat.cast_zero,mul_zero]
      exact mul_nonneg (by positivity) (weight_pos _ _ _).le
  unfold H at h
  linarith

theorem normal_of_whole {S : Set ℕ} (hs : meetsMultiples S) (x : ℕ → Bit)
    (h : Tendsto (wholeScore S x) atTop (𝓝 0)) : Normal x := by
  rw [sparseEvenLaw_proof S hs]
  intro I hi he ht
  obtain ⟨J,hj,rfl⟩ := even_boundary hi he
  let r := J.max' hj + 1
  have hr : 0 < r := Nat.succ_pos _
  have hJ : J ⊆ range r := fun j hj' ↦ mem_range.mpr (Nat.lt_succ_of_le (le_max' J j hj'))
  let f := character x (J ∆ shift J 1)
  have hf (m) : |f m| ≤ 1 := (abs_character _ _ _).le
  rw [Metric.tendsto_nhds]
  intro ε hp
  let δ := ε^2/16
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hb,hB⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat 32).eventually (gt_mem_nhds hd))).exists
  have hc := (h.div_const ((1/4:ℝ)^r)).div_const ((1/2:ℝ)^B)
  rw [zero_div,zero_div] at hc
  have hm := depth_ratio.const_mul 2
  rw [mul_zero] at hm
  filter_upwards [guard_le,eventually_gt_atTop 0,
    log_steps.eventually (eventually_ge_atTop r), hc.eventually (gt_mem_nhds hd),
    (tendsto_const_div_atTop_nhds_zero_nat 1).eventually (gt_mem_nhds hd),
    hm.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with N hg hn hl hc' hn' hm'
  have hu (m) : |avg f (depth N) m ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.mpr ((avg_bound hf _ _).trans_eq abs_one.symm)).trans_eq (one_pow _)
  have hw := unweight hu (fun m ↦ sq_nonneg _) hb hn hg
  have ha := adjacent_le (x := x) hj hJ hn hr hl ht
  rw [mul_div_assoc,mul_comm,← le_div_iff₀ (by positivity)] at ha
  have hx := avg_sq_le (avg f (depth N)) N 0
  rw [avg_zero (fun m ↦ avg f (depth N) m ^ 2)] at hx
  have hy : |avg (avg f (depth N)) N 0| < ε/2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs]
    refine ((hx.trans hw).trans_lt (add_lt_add (add_lt_add
      ((div_le_div_of_nonneg_right ha (by positivity)).trans_lt hc') hB) hn')).trans ?_
    unfold δ
    nlinarith
  rw [← mul_div_assoc] at hm'
  have hz := (avg_close hf (depth_pos N) N 0).trans_lt hm'
  have hw' := abs_sub (avg (avg f (depth N)) N 0)
    (avg (avg f (depth N)) N 0 - avg f N 0)
  rw [sub_sub_cancel] at hw'
  rw [Real.dist_eq,sub_zero,bias,← avg_zero]
  exact hw'.trans_lt ((add_lt_add hy hz).trans_eq (add_halves ε))

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.normal_of_whole
