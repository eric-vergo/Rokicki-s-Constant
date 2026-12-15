/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderMask
import research.PrimeXorRank
import research.PrimeXorSlices

/-! # Uniform approximation of the filtered score by whole squares -/

open Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

theorem by_rank (N : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ range N, ∑ m ∈ range n, g m n) =
      ∑ k ∈ range N, ∑ m ∈ range (N-(k+1)), g m (m+(k+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ (fun k ↦
      ∑ m ∈ range (N+1-(k+1)), g m (m+(k+1)))]
    simp only [Nat.sub_self,range_zero,sum_empty,add_zero]
    rw [← sum_range_reflect (fun m ↦ g m N),← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [show N+1-(k+1) = N-(k+1)+1 by omega,Finset.sum_range_succ]
    congr 2 <;> omega

theorem mass_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop,
    (∑ n ∈ range N, ∑ m ∈ range n, weight N m n) ≤ C*N := by
  obtain ⟨C,hc,hw⟩ := weightedRankBound_proof
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [hw,eventually_gt_atTop 0] with N hN hn
  rw [by_rank,add_mul,one_mul]
  have he (k : ℕ) (_ : k ∈ range N) :
      (∑ m ∈ range (N-(k+1)), weight N m (m+(k+1))) ≤
        (if k=0 then (N:ℝ) else 0) +
          ∑ m ∈ range (N-(k+1)), weight N m (m+(k+1))*k := by
    by_cases hk : k = 0
    · subst k
      simp only [ite_true,Nat.cast_zero,mul_zero,sum_const_zero,add_zero]
      exact (sum_le_sum fun _ _ ↦ weight_le_one _ _ _).trans (by simp)
    · rw [ite_eq_right hk,zero_add]
      exact sum_le_sum fun _ _ ↦ le_mul_of_one_le_right (weight_pos _ _ _).le
        (show (1:ℝ) ≤ k by exact_mod_cast Nat.pos_of_ne_zero hk)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hn)]
  exact add_le_add le_rfl hN

private theorem pair_bound (S : Set ℕ) (x : ℕ → Bit) (L m d : ℕ) (hl : 0 < L) :
    |(∑ r ∈ Ioc 0 L, (1/4:ℝ)^r * ∑ J ∈ (range r).powerset with J.Nonempty,
        selected S x L m (J ∆ shift J d)) -
      ∑ r ∈ Ioc 0 L, (1/4:ℝ)^r * ∑ J ∈ (range r).powerset with J.Nonempty,
        whole S x L m (J ∆ shift J d)| ≤
      4 * (∑' r : ℕ, (r:ℝ)^2 * (1/2:ℝ)^r) / L := by
  have hg : Summable (fun r : ℕ ↦ (r:ℝ)^2 * (1/2:ℝ)^r) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu := hg.sum_le_tsum (Ioc 0 L) fun _ _ ↦ by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (show (0:ℝ) ≤ 4 by norm_num)) (Nat.cast_nonneg L))
  rw [mul_sum,sum_div]
  apply sum_le_sum
  intro r _
  let T := (range r).powerset.filter (fun J ↦ J.Nonempty)
  have hc : (T.card:ℝ) ≤ (2:ℝ)^r := by
    have hu : T.card ≤ (range r).powerset.card := card_le_card (filter_subset _ _)
    rw [card_powerset,card_range] at hu
    exact_mod_cast hu
  have hb (J) (hJ : J ∈ T) :
      |selected S x L m (J ∆ shift J d) - whole S x L m (J ∆ shift J d)| ≤
        (2*(r:ℝ))^2 / L := by
    have ha : J.card ≤ r := (card_le_card (mem_powerset.mp (mem_filter.mp hJ).1)).trans_eq
      (card_range _)
    have h : (J ∆ shift J d).card ≤ 2*r := by
      refine (card_le_card symmDiff_subset_union).trans ((card_union_le _ _).trans ?_)
      rw [DampedRace.shift,card_image_of_injective _ (add_right_injective _)]
      omega
    exact (maskLossLaw_proof S x L m _ hl).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _) (by positivity))
  rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/4:ℝ)^r)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum hb)) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
    (by positivity)) (by positivity)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,show (1/4:ℝ)*2=1/2 by norm_num]
  ring

theorem orderApproxLaw_proof : orderApproxLaw := by
  intro S x
  obtain ⟨C,hc,hw⟩ := mass_bound
  let A := 4 * (∑' r : ℕ, (r:ℝ)^2 * (1/2:ℝ)^r)
  have ha : 0 ≤ A := mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (C*A)).comp log_steps
  apply squeeze_zero_norm' _ ht
  filter_upwards [hw,eventually_gt_atTop 0] with N hN hn
  have hl := depth_pos N
  rw [Real.norm_eq_abs,orderScore,wholeScore,← sub_div,abs_div,Nat.abs_cast,
    ← sum_sub_distrib]
  change _ ≤ C*A/(depth N:ℝ)
  have hu := mul_le_mul_of_nonneg_right hN (show 0 ≤ A/(depth N:ℝ) by positivity)
  refine le_trans ?_ ((div_le_div_of_nonneg_right hu (Nat.cast_nonneg N)).trans_eq (by field_simp))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [sum_mul]
  apply sum_le_sum
  intro n _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro m _
  rw [← mul_sub,abs_mul,abs_of_pos (weight_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (pair_bound S x _ m (n-m) hl) (weight_pos _ _ _).le

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.orderApproxLaw_proof
