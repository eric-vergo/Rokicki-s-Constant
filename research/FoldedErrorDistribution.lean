/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FoldedErrorNormalityTargets

/-! # Threshold frequencies and stability of the uniform distribution -/

open Filter Topology Finset

namespace RokickiConstant.CrossBase

/-- Fraction of the first N indices that satisfy a decidable condition. -/
noncomputable def frequency (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical exact (((range N).filter P).card : ℝ) / N

theorem frequency_mono {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (N : ℕ) :
    frequency P N ≤ frequency Q N := by
  classical
  unfold frequency
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,h n (mem_filter.mp hn).2⟩

theorem frequency_nonneg (P : ℕ → Prop) (N : ℕ) : 0 ≤ frequency P N := by
  unfold frequency
  positivity

theorem frequency_le_one (P : ℕ → Prop) (N : ℕ) : frequency P N ≤ 1 := by
  classical
  by_cases h : N = 0
  · simp [frequency,h]
  apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
  rw [one_mul]
  exact_mod_cast ((card_le_card (filter_subset P (range N))).trans_eq (card_range N))

/-- Discarding exceptions below K changes a frequency bound by at most K/N. -/
theorem frequency_le_of_tail {P Q : ℕ → Prop} {K : ℕ} (h : ∀ n ≥ K, P n → Q n) (N : ℕ) :
    frequency P N ≤ frequency Q N + K/N := by
  classical
  have hs : (range N).filter P ⊆ (range N).filter Q ∪ range K := by
    intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    by_cases hk : n < K
    · exact mem_union_right _ (mem_range.mpr hk)
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h n (le_of_not_gt hk) hp⟩)
  unfold frequency
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans_eq (by rw [card_range]))

/-- The uniform real distribution is unchanged by a perturbation tending to zero. -/
theorem UnitUniform.of_sub_tendsto_zero {u v : ℕ → ℝ} (hu : UnitUniform u)
    (h : Tendsto (fun n ↦ v n - u n) atTop (𝓝 0)) : UnitUniform v := by
  intro t ht ht'
  change Tendsto (frequency fun n ↦ v n < t) _ _
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨l,hl,hl'⟩ := exists_between (max_lt ht ha)
    have hbound := h.eventually_lt_const (show 0 < t-l by linarith)
    obtain ⟨K,hK⟩ := eventually_atTop.mp hbound
    have hh := (hu l (lt_of_le_of_lt (le_max_left _ _) hl) (hl'.trans ht')).sub
      (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ))
    have he := (tendsto_order.mp hh).1 _ (show a < l-0 by linarith [le_max_right 0 a])
    filter_upwards [he] with N hN
    have hm := frequency_le_of_tail (P := fun n ↦ u n < l) (Q := fun n ↦ v n < t)
      (K := K) (fun n hn hu ↦ by linarith [hK n hn]) N
    change a < frequency (fun n ↦ u n < l) N-K/N at hN
    linarith
  · intro a ha
    obtain ⟨l,hl,hl'⟩ := exists_between (lt_min ht' ha)
    obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp h).1 _ (show t-l < 0 by linarith))
    have hh := (hu l (ht.trans hl) (hl'.trans_le (min_le_left _ _))).add
      (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ))
    have he := hh.eventually_lt_const (show l+0 < a by linarith [min_le_right 1 a])
    filter_upwards [he] with N hN
    exact (frequency_le_of_tail (P := fun n ↦ v n < t) (Q := fun n ↦ u n < l)
      (K := K) (fun n hn hv ↦ by linarith [hK n hn]) N).trans_lt hN

/-- Strict and closed threshold tests have the same limit, including at zero and one. -/
theorem UnitUniform.threshold {u : ℕ → ℝ} (hu : UnitUniform u) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) {P : ℕ → Prop}
    (hl : ∀ n, u n < t → P n) (hr : ∀ n, P n → u n ≤ t) :
    Tendsto (frequency P) atTop (𝓝 t) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases ha' : a < 0
    · exact .of_forall fun N ↦ ha'.trans_le (frequency_nonneg _ N)
    obtain ⟨l,hal,hlt⟩ := exists_between ha
    have hlim := hu l (lt_of_le_of_lt (le_of_not_gt ha') hal) (hlt.trans_le ht')
    filter_upwards [(tendsto_order.mp hlim).1 _ hal] with N hN
    exact hN.trans_le (frequency_mono (fun n hn ↦ hl n (lt_trans hn hlt)) N)
  · intro a ha
    by_cases ha' : 1 < a
    · exact .of_forall fun N ↦ (frequency_le_one _ N).trans_lt ha'
    obtain ⟨l,htl,hla⟩ := exists_between ha
    have hlim := hu l (ht.trans_lt htl) (hla.trans_le (le_of_not_gt ha'))
    filter_upwards [hlim.eventually_lt_const hla] with N hN
    exact (frequency_mono (fun n hn ↦ (hr n hn).trans_lt htl) N).trans_lt hN

/-- A closed interval has its length as limiting frequency under the uniform law. -/
theorem UnitUniform.closedInterval {u : ℕ → ℝ} (hu : UnitUniform u) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (frequency fun n ↦ u n ∈ Set.Icc a b) atTop (𝓝 (b-a)) := by
  classical
  have hlo := hu.threshold ha (hab.trans hb) (P := fun n ↦ u n < a)
    (fun _ h ↦ h) (fun _ h ↦ h.le)
  have hhi := hu.threshold (ha.trans hab) hb (P := fun n ↦ u n ≤ b)
    (fun _ h ↦ h.le) (fun _ h ↦ h)
  apply (hhi.sub hlo).congr
  intro N
  have H := card_filter_add_card_filter_not (s := (range N).filter fun n ↦ u n ≤ b)
    (fun n ↦ u n < a)
  rw [filter_filter,filter_filter] at H
  have e₁ : ((range N).filter fun n ↦ u n ≤ b ∧ u n < a) =
      (range N).filter fun n ↦ u n < a :=
    filter_congr fun _ _ ↦ ⟨And.right,fun h ↦ ⟨h.le.trans hab,h⟩⟩
  have e₂ : ((range N).filter fun n ↦ u n ≤ b ∧ ¬ u n < a) =
      (range N).filter fun n ↦ u n ∈ Set.Icc a b :=
    filter_congr fun _ _ ↦ by simp [Set.mem_Icc,and_comm]
  rw [e₁,e₂] at H
  unfold frequency
  rw [← H]
  push_cast
  ring_nf
  rw [mul_comm]
  congr 4

end RokickiConstant.CrossBase
