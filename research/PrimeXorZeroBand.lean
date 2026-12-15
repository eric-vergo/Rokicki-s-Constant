/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorDivergenceMass

/-! # Squares contributed by a sparse constant block at all medium ranks -/

open Filter Topology Finset
open scoped symmDiff
namespace RokickiConstant.PrimeXor.Divergence
open MarkedMoments GapWords DampedRace Kernel

variable {S : Set ℕ} {x : ℕ → Bit} {q j K N m d : ℕ} {w : ℝ → ℝ}

private theorem retained (hq : 0 < q) (hs : 4*q ∈ S)
    (hd : q ≤ d) (hl : q ≤ depth N) (hz : ∀ n ∈ Ico (N-4*K) N, x n = 0)
    (hm : m ∈ Ico (N-4*K) (N-2*K)) (hk : d ≤ K) (hh : 2*depth N ≤ K) :
    (1/4:ℝ)^q ≤ statistic S x N m (m+d) := by
  let J := range q
  let I := J ∆ shift J d
  have hi : 2*I.card ∈ S := by
    have he : Disjoint J (shift J d) := by
      apply disjoint_left.mpr
      intro a ha h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have := mem_range.mp ha
      omega
    rw [show I = J ∪ shift J d from symmDiff_eq_union he,card_union_of_disjoint he,
      DampedRace.shift,card_image_of_injective _ (add_right_injective _),show J = range q from rfl,
      card_range,show 2*(q+q) = 4*q by omega]
    exact hs
  have hc (i) (hi' : i ∈ range (depth N)) : character x I (m+i) = 1 := by
    apply prod_eq_one
    intro a ha
    have hu : a < d+q := by
      rcases mem_union.mp (symmDiff_subset_union ha) with h|h
      · have := mem_range.mp h
        omega
      obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      have := mem_range.mp hr
      omega
    obtain ⟨hm₀,hm₁⟩ := mem_Ico.mp hm
    have := mem_range.mp hi'
    rw [hz _ (mem_Ico.mpr ⟨by omega,by omega⟩)]
    simp [sign]
  have he : whole S x (depth N) m I = 1 := by
    rw [whole,ite_eq_left hi,sum_congr rfl hc,sum_const,card_range,nsmul_eq_mul,mul_one,
      div_self (by have := depth_pos N; positivity),one_pow]
  unfold statistic packet
  rw [Nat.add_sub_cancel_left]
  refine le_trans ?_ (single_le_sum (fun r _ ↦ mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ whole_nonneg _ _ _ _ _)) (mem_Ioc.mpr ⟨hq,hl⟩))
  have hj : J ∈ (range q).powerset.filter (fun J ↦ J.Nonempty) :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),nonempty_range_iff.mpr hq.ne'⟩
  refine le_mul_of_one_le_right (by positivity) (le_trans he.symm.le ?_)
  exact single_le_sum (fun _ _ ↦ whole_nonneg _ _ _ _ _) hj

private theorem overlap_lower (hj : 8 ≤ j) (hd : 0 < d) (hk : d ≤ K)
    (hg : oddPrime (j*K) ≤ 32*(j*K)*depth (j*K)) :
    1 / (2*(j:ℝ)) ≤
      (∑ m ∈ range (j*K-d), (overlap (width (64*j*d) (j*K)) m (m+d) : ℝ) *
        (if m ∈ Ico (j*K-4*K) (j*K-2*K) then 1 else 0)) /
          (width (64*j*d) (j*K) * ((j*K : ℕ) : ℝ)) := by
  have hj' : 0 < j := by omega
  have hk' := hd.trans_le hk
  have hn : 8*K ≤ j*K := Nat.mul_le_mul_right K hj
  let T := Ico (j*K-4*K) (j*K-2*K)
  let f m : ℝ := if m ∈ T then 1 else 0
  have hf (m) : |f m| ≤ 1 := by unfold f; split <;> norm_num
  have hu := (abs_le.mp (remove_weight f hf (K := d) (by omega)
    (B := 64*j*d) (by positivity) (by positivity) hg)).2
  have he : (∑ m ∈ range (j*K), f m) = ((2*K : ℕ) : ℝ) := by
    have ht : (range (j*K)).filter (· ∈ T) = T := by
      ext m
      simp only [mem_filter,mem_range,T,mem_Ico]
      omega
    unfold f
    rw [sum_boole,ht]
    unfold T
    rw [Nat.card_Ico,show j*K-2*K-(j*K-4*K) = 2*K by omega]
  rw [he] at hu
  refine le_trans ?_ (sub_le_comm.mp hu)
  push_cast
  field_simp
  linarith [Nat.cast_le (α := ℝ) |>.mpr hk]

theorem rank_lower (hw : admissible w) (hj : 8 ≤ j) (hq : 0 < q) (hs : 4*q ∈ S)
    (hg : oddPrime (j*K) ≤ 32*(j*K)*depth (j*K))
    (hl : q ≤ depth (j*K)) (hh : 2*depth (j*K) ≤ K)
    (hz : ∀ n ∈ Ico (j*K-4*K) (j*K), x n = 0) (hd : q ≤ d) (hk : d ≤ K) :
    (1/4:ℝ)^q / (2*j) * w (((64*j*d : ℕ) : ℝ)) ≤
      (∑ m ∈ range (j*K-d), w (distance (j*K) m (m+d)) *
        statistic S x (j*K) m (m+d)) / ((j*K : ℕ) : ℝ) := by
  have hd' := hq.trans_le hd
  have hj' : 0 < j := by omega
  let N := j*K
  let H := width (64*j*d) N
  have hH : 0 < (H:ℝ) := by unfold H width; positivity
  have hp := hw.2 ((64*j*d : ℕ) : ℝ) (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div,div_eq_mul_one_div (_ * _) (2*(j:ℝ))]
  refine (mul_le_mul_of_nonneg_left (overlap_lower hj hd' hk hg) (by positivity)).trans ?_
  rw [← mul_div_assoc,← div_div,mul_sum,sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro m _
  have hp' := hw.2 _ (distance_nonneg N m (m+d))
  have hn := mul_nonneg hp'.le (statistic_nonneg S x N m (m+d))
  by_cases hm : m ∈ Ico (N-4*K) (N-2*K)
  · rw [ite_eq_left hm,mul_one]
    by_cases hd : distance N m (m+d) ≤ ((64*j*d : ℕ) : ℝ)
    · rw [mul_div_assoc]
      refine (mul_le_of_le_one_right (by positivity)
        ((div_le_iff₀ hH).mpr (by rw [one_mul]; exact Nat.cast_le.mpr (Nat.sub_le _ _)))).trans ?_
      rw [mul_comm]
      exact mul_le_mul (hw.1 (distance_nonneg _ _ _) (Set.mem_Ici.mpr (Nat.cast_nonneg _)) hd)
        (retained hq hs ‹q ≤ d› hl hz hm hk hh) (by positivity) hp'.le
    have hh : overlap H m (m+d) = 0 :=
      Nat.sub_eq_zero_of_le (le_of_not_ge (mt distance_le.mpr hd))
    rw [hh,Nat.cast_zero,mul_zero,zero_div]
    exact hn
  rw [ite_eq_right hm,mul_zero,mul_zero,zero_div]
  exact hn

end RokickiConstant.PrimeXor.Divergence

#print axioms RokickiConstant.PrimeXor.Divergence.rank_lower
