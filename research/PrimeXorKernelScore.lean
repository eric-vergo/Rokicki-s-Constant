/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorKernelTransfer
import research.PrimeXorOrderReverse

/-! # Passing between signed scores and nonnegative pair statistics -/

open Finset Filter Topology MeasureTheory
open scoped symmDiff
namespace RokickiConstant.PrimeXor.Kernel
open GapWords DampedRace

/-- Sum the mask contributions before applying a physical weight. -/
noncomputable def packet (F : Finset ℕ → ℝ) (L d : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 L, (1/4:ℝ)^r *
    ∑ J ∈ (range r).powerset with J.Nonempty, F (J ∆ shift J d)

private theorem packet_bound (F : Finset ℕ → ℝ) (L d : ℕ) (g : ℕ → ℝ)
    (hg : ∀ r, 0 ≤ g r) (hf : ∀ I : Finset ℕ, ∀ r : ℕ, I.card ≤ 2*r → |F I| ≤ g r) :
    |packet F L d| ≤ ∑ r ∈ Ioc 0 L, (1/2:ℝ)^r * g r := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro r _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/4:ℝ)^r)]
  let T := (range r).powerset.filter (fun J ↦ J.Nonempty)
  have h (J) (hJ : J ∈ T) : |F (J ∆ shift J d)| ≤ g r := by
    apply hf
    have ha : J.card ≤ r := (card_le_card (mem_powerset.mp (mem_filter.mp hJ).1)).trans_eq
      (card_range _)
    refine (card_le_card symmDiff_subset_union).trans ((card_union_le _ _).trans ?_)
    rw [DampedRace.shift,card_image_of_injective _ (add_right_injective _)]
    omega
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h))
    (by positivity)).trans ?_
  have hc : (T.card:ℝ) ≤ (2:ℝ)^r := by
    have hu : T.card ≤ (range r).powerset.card := card_le_card (filter_subset _ _)
    rw [card_powerset,card_range] at hu
    exact_mod_cast hu
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (hg r))
    (by positivity)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,show (1/4:ℝ)*2=1/2 by norm_num]

variable (S : Set ℕ) (x : ℕ → Bit)

noncomputable def statistic (N m n : ℕ) : ℝ := packet (whole S x (depth N) m) (depth N) (n-m)

theorem statistic_nonneg (N m n : ℕ) : 0 ≤ statistic S x N m n := by
  unfold statistic packet
  exact sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ whole_nonneg _ _ _ _ _)

theorem statistic_le (N m n : ℕ) : statistic S x N m n ≤ 1 := by
  unfold statistic
  refine (le_abs_self _).trans ((packet_bound _ _ _ (fun _ ↦ 1) (fun _ ↦ zero_le_one) ?_).trans ?_)
  · intro I r _
    rw [abs_of_nonneg (whole_nonneg _ _ _ _ _)]
    unfold whole
    split
    · have hf (m) := (abs_character x I m).le
      exact (sq_le_sq.mpr ((avg_bound hf _ m).trans_eq abs_one.symm)).trans_eq (one_pow _)
    norm_num
  simpa using geom_interval 0 (depth N) (Nat.zero_le _)

noncomputable def loss : ℝ := 4 * ∑' r : ℕ, (r:ℝ)^2 * (1/2:ℝ)^r

theorem loss_nonneg : 0 ≤ loss :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)

private theorem packet_loss (N m n : ℕ) :
    |packet (selected S x (depth N) m) (depth N) (n-m) - statistic S x N m n| ≤
      loss / depth N := by
  let L := depth N
  let F I := selected S x L m I - whole S x L m I
  have e : packet (selected S x L m) L (n-m) - statistic S x N m n = packet F L (n-m) := by
    simp only [packet,F,statistic,sum_sub_distrib,mul_sub,L]
  rw [e]
  refine (packet_bound F L (n-m) (fun r ↦ (2*(r:ℝ))^2/L) (fun _ ↦ by positivity) ?_).trans ?_
  · intro I r hi
    exact (maskLossLaw_proof S x L m I (depth_pos N)).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi) _) (by positivity))
  have hg : Summable (fun r : ℕ ↦ (r:ℝ)^2 * (1/2:ℝ)^r) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hg.sum_le_tsum (Ioc 0 L) (fun _ _ ↦ by positivity)) (show (0:ℝ) ≤ 4 by norm_num))
    (Nat.cast_nonneg L))
  rw [mul_sum,sum_div]
  exact le_of_eq (sum_congr rfl fun _ _ ↦ by ring)

theorem score_loss {v : ℝ → ℝ} (hv : admissible v) (N : ℕ) :
    |physicalScore v S x N - energy v (statistic S x) N| ≤
      (∑ n ∈ range N, ∑ m ∈ range n, v (distance N m n)) * (loss / depth N) / N := by
  rw [physicalScore,energy,← sub_div,abs_div,Nat.abs_cast,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [sum_mul]
  apply sum_le_sum
  intro n _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro m _
  have hp := hv.2 _ (distance_nonneg N m n)
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (packet_loss S x N m n) hp.le

theorem score_iff {v : ℝ → ℝ} (hv : admissible v) (hs : Summable (fun i : ℕ ↦ v i)) :
    Tendsto (physicalScore v S x) atTop (𝓝 0) ↔
      Tendsto (energy v (statistic S x)) atTop (𝓝 0) := by
  obtain ⟨A,ha,hu⟩ := mass hv hs
  have h : Tendsto (fun N ↦ physicalScore v S x N - energy v (statistic S x) N)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_div_atTop_nhds_zero_nat (A*loss)).comp log_steps)
    filter_upwards [hu,eventually_gt_atTop 0] with N hN hn
    rw [Real.norm_eq_abs]
    change _ ≤ A*loss/(depth N:ℝ)
    refine (score_loss S x hv N).trans ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN
      (div_nonneg loss_nonneg (Nat.cast_nonneg _))) (Nat.cast_nonneg N)).trans_eq
      (by have := depth_pos N; field_simp)
  constructor
  · intro ht
    simpa only [sub_zero,sub_sub_cancel] using ht.sub h
  intro ht
  simpa only [zero_add,sub_add_cancel] using h.add ht

end RokickiConstant.PrimeXor.Kernel

#print axioms RokickiConstant.PrimeXor.Kernel.score_loss
#print axioms RokickiConstant.PrimeXor.Kernel.score_iff
