/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderMoving
import research.PrimeXorOrderReverse

/-! # Sufficiency of a sparse set of orders in the physical prime score -/

open Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

namespace Orders

noncomputable def piece (S : Set ℕ) (x : ℕ → Bit) (N k r : ℕ) : ℝ :=
  (∑ m ∈ range (N-(k+1)), weight N m (m+(k+1)) *
    ((1/2:ℝ)^r * ∑ J ∈ (range r).powerset with J.Nonempty,
      whole S x (depth N) m (J ∆ shift J (k+1)))) / N

noncomputable def lag (S : Set ℕ) (x : ℕ → Bit) (N k : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 (depth N), (1/2:ℝ)^r * piece S x N k r

theorem whole_eq (S : Set ℕ) (x : ℕ → Bit) (N : ℕ) :
    wholeScore S x N = ∑ k ∈ range N, lag S x N k := by
  rw [wholeScore,by_rank,sum_div]
  apply sum_congr rfl
  intro k _
  simp only [Nat.add_sub_cancel_left,lag,piece,mul_sum,← mul_div_assoc,← sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun r _ ↦ sum_congr rfl fun m _ ↦ by
    rw [show (1/4:ℝ)^r = (1/2:ℝ)^r * (1/2:ℝ)^r by rw [← mul_pow]; norm_num]
    ac_rfl

variable (S : Set ℕ) (x : ℕ → Bit)

theorem piece_nonneg (N k r : ℕ) : 0 ≤ piece S x N k r :=
  div_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (weight_pos _ _ _).le
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ whole_nonneg _ _ _ _ _))) (by positivity)

private theorem whole_le (I : Finset ℕ) (L m : ℕ) : whole S x L m I ≤ 1 := by
  unfold whole
  split
  · have hf (m) := (abs_character x I m).le
    exact (sq_le_sq.mpr ((avg_bound hf L m).trans_eq abs_one.symm)).trans_eq (one_pow _)
  · norm_num

theorem piece_le (N k r : ℕ) : piece S x N k r ≤ mass N k := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro m _
  apply mul_le_of_le_one_right (weight_pos _ _ _).le
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ whole_le S x _ _ _)
    (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  have hc : ((range r).powerset.filter (fun J ↦ J.Nonempty)).card ≤ 2^r :=
    (card_le_card (filter_subset _ _)).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left (show
    (((range r).powerset.filter (fun J ↦ J.Nonempty)).card:ℝ) ≤ (2:ℝ)^r by exact_mod_cast hc)
    (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)

theorem lag_nonneg (N k : ℕ) : 0 ≤ lag S x N k :=
  sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (piece_nonneg S x _ _ _)

theorem lag_le (N k : ℕ) : lag S x N k ≤ mass N k := by
  refine (sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (piece_le S x N k r)
    (show 0 ≤ (1/2:ℝ)^r by positivity)).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left ((piece_nonneg S x N k 1).trans (piece_le S x N k 1))
    ((geom_interval 0 _ (Nat.zero_le _)).trans_eq (pow_zero _))

theorem piece_limit (hx : selectedDecay S x) (k r : ℕ) :
    Tendsto (fun N ↦ piece S x N k r) atTop (𝓝 0) := by
  let T := (range r).powerset.filter (fun J ↦ J.Nonempty)
  have hi (J) (hj : J ∈ T) : (J ∆ shift J (k+1)).Nonempty := by
    simpa [DampedRace.shift] using shift_distinct (mem_filter.mp hj).2 (by omega : 0 ≠ k+1)
  have hv (I : Finset ℕ) (hI : I.Nonempty) :
      Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, whole S x (depth N) m I) / N) atTop (𝓝 0) := by
    by_cases hu : 2 * I.card ∈ S
    · simpa only [whole,hu,ite_true,avg,Nat.zero_add] using moving_of_selected hx hI hu
    · simp [whole,hu]
  have ht := tendsto_finsetSum T fun J hj ↦ hv _ (hi J hj)
  simp only [sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ piece_nonneg _ _ _ _ _) (Eventually.of_forall fun N ↦ ?_)
  rw [piece,← sum_div,sum_comm (s := T)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N (k+1)))
    (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ whole_nonneg _ _ _ _ _))
  apply sum_le_sum
  intro m _
  refine le_trans (mul_le_of_le_one_left (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ whole_nonneg _ _ _ _ _)) (weight_le_one _ _ _)) ?_
  refine le_trans (mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ whole_nonneg _ _ _ _ _)
    (pow_le_one₀ (by norm_num) (by norm_num))) ?_
  exact le_rfl

private theorem lag_limit (h : selectedDecay S x) (k : ℕ) :
    Tendsto (fun N ↦ lag S x N k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/2 := by positivity
  obtain ⟨R,hr⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds hp)).exists
  have ht := tendsto_finsetSum (Ioc 0 R) fun r _ ↦ (piece_limit S x h k r).const_mul ((1/2:ℝ)^r)
  simp only [mul_zero,sum_const_zero] at ht
  filter_upwards [DampedRace.log_steps.eventually (eventually_ge_atTop R),
    ht.eventually (gt_mem_nhds hp)] with N hn hs
  change R ≤ depth N at hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (lag_nonneg S x _ _)]
  have hu : Ioc 0 (depth N) = Ioc 0 R ∪ Ioc R (depth N) := by ext; simp; omega
  rw [lag,hu,sum_union (show Disjoint (Ioc 0 R) (Ioc R (depth N)) from
    disjoint_left.mpr fun _ ha hb ↦ (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2)]
  have htail := (sum_le_sum (s := Ioc R (depth N)) fun r _ ↦
    mul_le_of_le_one_right (show 0 ≤ (1/2:ℝ)^r by positivity)
      ((piece_le S x N k r).trans (mass_le_one _ _))).trans (geom_interval _ _ hn)
  exact (add_lt_add hs (htail.trans_lt hr)).trans_eq (add_halves ε)

/-- Truncate the lag first. Its tail is bounded by the first weighted rank moment. -/
theorem whole_of_selected (h : selectedDecay S x) : Tendsto (wholeScore S x) atTop (𝓝 0) := by
  obtain ⟨C,_,hw⟩ := weightedRankBound_proof
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/2 := by positivity
  obtain ⟨T,ht,ht'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hp))).exists
  have hf := tendsto_finsetSum (range T) fun k _ ↦ lag_limit S x h k
  simp only [sum_const_zero] at hf
  filter_upwards [eventually_ge_atTop T,hw,hf.eventually (gt_mem_nhds hp)] with N hn hN hs
  have hn' : 0 < N := ht.trans_le hn
  let P := (range N).filter (T ≤ ·)
  have htail : ∑ k ∈ P, lag S x N k ≤ C/T := by
    rw [le_div_iff₀ (by positivity),sum_mul]
    calc
      _ ≤ ∑ k ∈ P, mass N k * k := by
        apply sum_le_sum
        intro k hk
        exact mul_le_mul (lag_le S x _ _) (Nat.cast_le.mpr (mem_filter.mp hk).2)
          (by positivity) ((lag_nonneg S x _ _).trans (lag_le S x _ _))
      _ ≤ ∑ k ∈ range N, mass N k * k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
          mul_nonneg ((lag_nonneg S x _ _).trans (lag_le S x _ _)) (by positivity)
      _ ≤ C := by
        simp only [mass,div_mul_eq_mul_div,← sum_div,sum_mul]
        exact (div_le_iff₀ (by positivity)).mpr hN
  rw [Real.dist_eq,sub_zero,whole_eq,abs_of_nonneg (sum_nonneg fun _ _ ↦ lag_nonneg S x _ _)]
  have hu : range N = range T ∪ P := by ext; simp [P]; omega
  rw [hu,sum_union (show Disjoint (range T) P from disjoint_left.mpr
    fun _ ha hb ↦ (mem_range.mp ha).not_ge (mem_filter.mp hb).2)]
  exact (add_lt_add hs (htail.trans_lt ht')).trans_eq (add_halves ε)

end Orders

theorem order_of_selected {S : Set ℕ} {x : ℕ → Bit} (h : selectedDecay S x) :
    Tendsto (orderScore S x) atTop (𝓝 0) := by
  simpa only [sub_add_cancel,add_zero] using
    (orderApproxLaw_proof S x).add (Orders.whole_of_selected S x h)

theorem orderSufficientLaw_proof : orderSufficientLaw := by
  intro S hs x
  have ht := orderApproxLaw_proof S x
  constructor
  · intro hx
    exact order_of_selected (fun I hi _ ↦ (normal_iff_bias x).mp hx I hi)
  · intro h
    apply normal_of_whole hs
    have hu := h.sub ht
    simpa only [sub_sub_cancel,sub_zero] using hu

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.orderSufficientLaw_proof
