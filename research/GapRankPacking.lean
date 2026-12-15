/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankCode
import research.GapPacketUniform

/-! # Many bounded interior words when the mean code is small -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem rank_word_loss {N h M : ℕ} {f : ℕ → ℕ} {I : Finset ℕ}
    (hi : I ⊆ Ico N (2*N)) (hh : ∀ i ∈ I, i+h < 2*N) :
    (((I.filter fun i ↦ ¬∀ j ≤ h, f (i+j) < M).card:ℝ) * M) ≤
      ((h:ℝ)+1)*(∑ i ∈ Ico N (2*N), (f i:ℝ)) := by
  rw [← nsmul_eq_mul,← sum_const]
  let S := I.filter fun i ↦ ¬∀ j ≤ h, f (i+j) < M
  refine le_trans (b := ∑ i ∈ S, ∑ j ∈ range (h+1), (f (i+j):ℝ)) ?_ ?_
  · refine sum_le_sum fun i hm ↦ ?_
    have he := (mem_filter.mp hm).2
    push Not at he
    obtain ⟨j,hj,he⟩ := he
    exact (Nat.cast_le.mpr he).trans (single_le_sum (f := fun j ↦ (f (i+j):ℝ))
      (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj)))
  · rw [sum_comm]
    have hb (j : ℕ) (hj : j ∈ range (h+1)) :
        ∑ i ∈ S, (f (i+j):ℝ) ≤ ∑ i ∈ Ico N (2*N), (f i:ℝ) := by
      have hx : S.image (·+j) ⊆ Ico N (2*N) := by
        intro x hx
        obtain ⟨i,hu,rfl⟩ := mem_image.mp hx
        have ha := (mem_filter.mp hu).1
        have := hh i ha
        have := (mem_Ico.mp (hi ha)).1
        have := mem_range.mp hj
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ ↦ by positivity))
      rw [sum_image (by intro i _ k _ he; exact Nat.add_right_cancel he)]
    exact (sum_le_sum hb).trans_eq (by simp)

theorem cheap_words (h : ℕ) :
    ∃ K R : ℝ, 0 < K ∧ 1 ≤ R ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M → ∀ f : ℕ → ℕ,
      8*((h:ℝ)+1)*(∑ i ∈ Ico N (2*N), (f i:ℝ)) ≤ N*M →
      ∃ I ⊆ Ico N (2*N), (N:ℝ)/2 ≤ I.card ∧ (∀ i ∈ I, i+h < 2*N) ∧
        (∀ i ∈ I, primeOffset i h ≤ ⌊K*log N⌋₊) ∧
        (∀ i ∈ I, controlled h ⌊K*log N⌋₊ R i) ∧
        (∀ i ∈ I, ∀ j ≤ h, f (i+j) < M) := by
  classical
  obtain ⟨K,hK,hb⟩ := wide_packet_rare h (by norm_num : (0:ℝ)<1/8)
  obtain ⟨R,hR,hu⟩ := uncontrolled_rare h hK (by norm_num : (0:ℝ)<1/8)
  refine ⟨K,R,hK,hR,?_⟩
  filter_upwards [hb,hu,eventually_ge_atTop (8*h)] with N hb' hu' hn M hm f hf
  let D := Ico N (2*N)
  let H := ⌊K*log N⌋₊
  let B := D.filter fun i ↦ H < primeOffset i h
  let U := D.filter fun i ↦ ¬controlled h H R i
  let E := Ico (2*N-h) (2*N)
  let I := D \ (B ∪ U ∪ E)
  have hi : I ⊆ D := sdiff_subset
  have hh (i) (hx : i ∈ I) : i+h < 2*N := by
    have hl := (mem_Ico.mp (hi hx)).2
    have he : i ∉ E := fun hy ↦ (mem_sdiff.mp hx).2 (mem_union.mpr (Or.inr hy))
    simp only [E,mem_Ico] at he
    omega
  have hv (i) (hx : i ∈ I) : primeOffset i h ≤ H ∧ controlled h H R i := by
    have hz := (mem_sdiff.mp hx).2
    simp only [mem_union,B,U,mem_filter,hi hx,true_and,not_or,not_lt,not_not] at hz
    exact hz.1
  refine ⟨I.filter fun i ↦ ∀ j ≤ h, f (i+j) < M,(filter_subset _ _).trans hi,?_,
    fun _ hx ↦ hh _ (mem_filter.mp hx).1,fun _ hx ↦ (hv _ (mem_filter.mp hx).1).1,
    fun _ hx ↦ (hv _ (mem_filter.mp hx).1).2,fun _ hx ↦ (mem_filter.mp hx).2⟩
  have he : E.card ≤ h := by rw [Nat.card_Ico]; omega
  have ha : N ≤ I.card + (B.card + U.card + h) := by
    have hl : D ⊆ I ∪ (B ∪ U ∪ E) := by
      intro i hx
      by_cases h : i ∈ B ∪ U ∪ E
      · exact mem_union.mpr (Or.inr h)
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,h⟩))
    rw [show N = D.card by simp [D,show 2*N-N=N by omega]]
    exact (card_le_card hl).trans ((card_union_le ..).trans
      (add_le_add le_rfl ((card_union_le ..).trans (add_le_add (card_union_le ..) he))))
  have ha' : (N:ℝ) ≤ I.card + ((B.card:ℝ)+U.card+h) := by exact_mod_cast ha
  change (B.card:ℝ) ≤ 1/8*N at hb'
  change (U.card:ℝ) ≤ 1/8*N at hu'
  have hn' : 8*(h:ℝ) ≤ N := by exact_mod_cast hn
  have hw : ((I.filter fun i ↦ ¬∀ j ≤ h, f (i+j) < M).card:ℝ) ≤ N/8 := by
    apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ) by positivity)
    linarith only [rank_word_loss (M := M) (f := f) hi hh,hf]
  have hx := congrArg (Nat.cast (R := ℝ))
    (card_filter_add_card_filter_not (s := I) (fun i ↦ ∀ j ≤ h, f (i+j) < M))
  rw [Nat.cast_add] at hx
  linarith only [ha',hb',hu',hn',hw,hx]

end RokickiConstant.GapCarry
