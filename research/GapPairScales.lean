/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankWheel
import research.GapPacketSieve

/-! # Simultaneous truncation of packet spans and singular factors at every scale -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open PrimeTupleSelberg

/-- All but N/u starts have span ≤ Au log N and controlled differences
with threshold (Au)². A depends on the packet length h, at most linearly. -/
theorem packet_scales :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ h ≤ N, ∀ u : ℝ, 1 ≤ u →
    let v := C*(h+1)*u
    let H := ⌊v*log N⌋₊
    ∃ J ⊆ Ico N (2*N), (∀ i ∈ J, primeOffset i h ≤ H) ∧
      (∀ i ∈ J, controlled h H (v^2) i) ∧
      (((Ico N (2*N)) \ J).card:ℝ) ≤ N/u := by
  classical
  obtain ⟨B,hB,h⟩ := bad_anchor_bound
  refine ⟨6+B,by linarith,?_⟩
  filter_upwards [h,prime_at_triple,eventually_gt_atTop 1] with N hb hp hn r hr u hu
  let v := (6+B)*((r:ℝ)+1)*u
  let H := ⌊v*log N⌋₊
  let I := Ico N (2*N)
  let W := I.filter fun i ↦ H < primeOffset i r
  let E := I.filter fun i ↦ ¬ controlled r H (v^2) i
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hu' := zero_lt_one.trans_le hu
  have hv : 0 < v := by unfold v; positivity
  have hw : (W.card:ℝ) * v ≤ r * (6*(N:ℝ)) := by
    apply le_of_mul_le_mul_right _ hx
    have hs (i) (hi : i ∈ W) : v*log N ≤ (primeOffset i r:ℝ) :=
      (Nat.lt_of_floor_lt (mem_filter.mp hi).2).le
    have ht := (sum_le_sum hs).trans ((sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (by intros; positivity)).trans
      (show ∑ i ∈ I, (primeOffset i r:ℝ) ≤ (r:ℝ)*allPrime (3*N) by
        exact_mod_cast primeOffset_sum N r hr))
    rw [sum_const,nsmul_eq_mul] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have he : (E.card:ℝ) * v ≤ ((r:ℝ)+1)*(B*N) := by
    have hs := (hb H (v^2) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_pos hv hx).le) (by positivity))
    have ht := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (uncontrolled_count N r H hr (v^2)))
      (show 0 ≤ v^2 * log N by positivity)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ht
    apply le_of_mul_le_mul_right _ (mul_pos hv hx)
    unfold E I
    linarith only [ht,mul_le_mul_of_nonneg_left hs (show 0 ≤ (r:ℝ)+1 by positivity)]
  refine ⟨I \ (W ∪ E),sdiff_subset,?_,?_,?_⟩
  · intro i hi
    exact not_lt.mp fun ht ↦ (mem_sdiff.mp hi).2
      (mem_union_left E (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ht⟩))
  · intro i hi
    by_contra ht
    exact (mem_sdiff.mp hi).2 (mem_union_right W (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ht⟩))
  have hs : I \ (I \ (W ∪ E)) ⊆ W ∪ E := by
    intro i hi
    by_contra h'
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h'⟩)
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add,le_div_iff₀ hu']
  apply le_of_mul_le_mul_left _ (show 0 < (6+B)*((r:ℝ)+1) by positivity)
  unfold v at hw he
  linarith only [hw,he,Nat.cast_nonneg N (α := ℝ)]

end RokickiConstant.GapCarry
