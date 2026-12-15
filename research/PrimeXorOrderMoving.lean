/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderMask
import research.PrimeXorMoving

/-! # Moving means of arbitrary sign characters under normality -/

open Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

private theorem shift_mul (x : ℕ → Bit) (I : Finset ℕ) (m i j : ℕ) :
    character x I (m+i) * character x I (m+j) =
      character x (shift I i ∆ shift I j) m := by
  have e (a : ℕ) : character x I (m+a) = character x (shift I a) m := by
    rw [character,character,DampedRace.shift,prod_image (Set.injOn_of_injective (add_right_injective a))]
    simp only [add_assoc]
  rw [e i,e j]
  generalize shift I i = A
  generalize shift I j = B
  have hu : A ∆ B = (A ∪ B) \ (A ∩ B) := by
    ext
    simp [mem_symmDiff]
    tauto
  have hi : A ∩ B ⊆ A ∪ B := (inter_subset_left).trans subset_union_left
  have hs : character x (A ∩ B) m ^ 2 = 1 := by rw [← sq_abs,abs_character,one_pow]
  unfold character at *
  rw [hu,← prod_union_inter,← prod_sdiff hi,mul_assoc,← sq,hs,mul_one]

/-- Every nonempty sign product at a selected order has vanishing mean. -/
def selectedDecay (S : Set ℕ) (x : ℕ → Bit) : Prop :=
  ∀ I : Finset ℕ, I.Nonempty → I.card ∈ S → Tendsto (bias x I) atTop (𝓝 0)

private theorem selected_fixed {x : ℕ → Bit} {S : Set ℕ} (hx : selectedDecay S x)
    {I : Finset ℕ} (hi : I.Nonempty) {K : ℕ} (hk : 0 < K) :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, selected (insert 0 S) x K m I) / N)
      atTop (𝓝 (1/(K:ℝ))) := by
  classical
  let t i j m := if (shift I i ∆ shift I j).card ∈ insert 0 S then
    character x I (m+i) * character x I (m+j) else 0
  have ht (i j : ℕ) : Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, t i j m) / N)
      atTop (𝓝 (if i=j then (1:ℝ) else 0)) := by
    split
    · rename_i he
      subst j
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hn
      simp [t,← sq,← sq_abs (character _ _ _),abs_character,hn.ne']
    · rename_i he
      have hne := shift_distinct hi he
      have hp := (card_pos.mpr hne).ne'
      by_cases hv : (shift I i ∆ shift I j).card ∈ S
      · simp only [t,Set.mem_insert_iff,hv,or_true,ite_true,shift_mul]
        exact hx _ hne hv
      · simp only [t,Set.mem_insert_iff,hp,hv,or_self,ite_false,sum_const_zero,zero_div]
        exact tendsto_const_nhds
  have hu := (tendsto_finsetSum (range K) fun i _ ↦
    tendsto_finsetSum (range K) fun j _ ↦ ht i j).div_const ((K:ℝ)^2)
  have he : (∑ i ∈ range K, ∑ j ∈ range K, if i=j then (1:ℝ) else 0) / (K:ℝ)^2 = 1/K := by
    have e (i : ℕ) (h : i ∈ range K) : (∑ j ∈ range K, if i=j then (1:ℝ) else 0) = 1 :=
      by rw [sum_ite_eq,ite_eq_left h]
    rw [sum_congr rfl e,sum_const,card_range,nsmul_eq_mul]
    field_simp
  rw [he] at hu
  refine hu.congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [selected,t,← sum_div,div_div]
  simp_rw [sum_comm (s := range K) (t := range N)]
  rw [mul_comm]
  congr 1
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> rfl

private theorem shift_bound {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1)
    {K M N : ℕ} (hk : 0 < K) (hm : 0 < M) (hn : 0 < N) :
    avg (fun m ↦ avg f M m ^ 2) N 0 ≤
      2 * (avg (fun m ↦ avg f K m ^ 2) N 0 + 2*M/N) + 2*(2*K/M)^2 := by
  let g m := avg f K m ^ 2
  have hg m : |g m| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ g m from sq_nonneg _)]
    exact (sq_le_sq.mpr ((avg_bound hf _ _).trans_eq abs_one.symm)).trans_eq (one_pow _)
  have h m : avg f M m ^ 2 ≤ 2*avg g M m + 2*(2*K/M)^2 := by
    have h₁ := avg_sq_le (avg f K) M m
    change _ ≤ avg g M m at h₁
    have h₂ := sq_le_sq.mpr ((avg_close hf hk M m).trans (le_abs_self _))
    nlinarith [sq_nonneg (2*avg (avg f K) M m - avg f M m)]
  have hu := (abs_le.mp (avg_close hg hm N 0)).2
  have hv : avg (avg g M) N 0 ≤ avg g N 0 + 2*M/N := by linarith
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
    le_rfl)
  rw [avg_zero,avg_zero]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun m _ ↦ h m) (by positivity)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem moving_of_selected {x : ℕ → Bit} {S : Set ℕ} (hx : selectedDecay S x)
    {I : Finset ℕ} (hi : I.Nonempty) (ho : 2 * I.card ∈ S) :
    Tendsto (fun N ↦ avg (fun m ↦ avg (character x I) (depth N) m ^ 2) N 0)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨K,hk,hK⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (1+(I.card:ℝ)^2)).eventually
      (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
  have ht := (selected_fixed hx hi hk).add_const ((I.card:ℝ)^2/K)
  have hm := depth_ratio.const_mul 2
  have hr := (tendsto_const_div_atTop_nhds_zero_nat (2*K:ℝ)).comp log_steps
  have hu := ((ht.add hm).const_mul 2).add ((hr.pow 2).const_mul 2)
  simp only [mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Function.comp_apply] at hu
  rw [add_div] at hK
  have hp : 2 * (1/(K:ℝ)+(I.card:ℝ)^2/K) < ε := by linarith
  have hf (m) := (abs_character x I m).le
  filter_upwards [eventually_gt_atTop 0,hu.eventually (gt_mem_nhds hp)] with N hn hN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold avg; positivity)]
  have hw : avg (fun m ↦ avg (character x I) K m ^ 2) N 0 ≤
      (∑ m ∈ range N, selected (insert 0 S) x K m I) / N + (I.card:ℝ)^2/K := by
    rw [avg_zero]
    have h (m) : avg (character x I) K m ^ 2 ≤
        selected (insert 0 S) x K m I + (I.card:ℝ)^2/K := by
      have hb := (abs_le.mp (maskLossLaw_proof (insert 0 S) x K m I hk)).1
      rw [whole,ite_eq_left (Set.mem_insert_of_mem _ ho)] at hb
      unfold avg
      linarith
    refine (div_le_div_of_nonneg_right (sum_le_sum fun m _ ↦ h m) (by positivity)).trans_eq ?_
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_div]
    congr 1
    field_simp
  rw [← mul_div_assoc 2 (depth N:ℝ)] at hN
  refine (shift_bound hf hk (depth_pos N) hn).trans_lt ?_
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hw le_rfl) (by norm_num : (0:ℝ) ≤ 2)) le_rfl) hN

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.moving_of_selected
