/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limiting proportions of a discrete statistic

Let finite populations `pop i` carry a statistic `f` with values in `ℕ`, and suppose that for
each fixed value `n` the proportion of the population with `f = n` tends to `w n`, where the
`w n` are nonnegative and sum to `1`. Then for every set of values `A`, the proportion with
`f ∈ A` tends to `∑ n ∈ A, w n`.

No uniformity in `n` is needed. The proportion with `f ∈ A` lies between the contribution of the
values below `N` and that contribution plus the proportion with `f ≥ N`. The latter is one minus
the finitely many atom proportions below `N`, so its limit is the tail `∑ n ≥ N, w n`, which is
small for large `N`.

## Main statements

* `RokickiConstant.tendsto_card_filter_div_card_of_atoms`: the transfer from atom proportions to
  the proportion of an arbitrary set of values.

## Tags

natural density, discrete distribution, limiting proportion
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Finset Topology

namespace RokickiConstant

variable {ι α : Type*}

/-- The count of a set of values is bounded below by its atoms below `N`, and above by those atoms
together with all elements whose value is at least `N`. -/
private theorem card_filter_le_and_le (s : Finset α) (f : α → ℕ) (A : ℕ → Prop)
    [DecidablePred A] (N : ℕ) :
    ∑ n ∈ range N, (if A n then #(s.filter (f · = n)) else 0) ≤ #(s.filter (A <| f ·)) ∧
      #(s.filter (A <| f ·)) + ∑ n ∈ range N, #(s.filter (f · = n)) ≤
        ∑ n ∈ range N, (if A n then #(s.filter (f · = n)) else 0) + #s := by
  classical
  have hfib (B : ℕ → Prop) [DecidablePred B] :
      #(s.filter fun x ↦ f x < N ∧ B (f x)) =
        ∑ n ∈ range N, if B n then #(s.filter (f · = n)) else 0 := by
    rw [card_eq_sum_card_fiberwise (f := f) (s := s.filter fun x ↦ f x < N ∧ B (f x))
      (t := (range N).filter B)
      (fun x hx ↦ mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2⟩),
      sum_filter]
    refine sum_congr rfl fun n hn ↦ ?_
    split_ifs with hB
    · congr 1
      ext x
      simp only [mem_filter, mem_range] at hn ⊢
      constructor
      · exact fun h ↦ ⟨h.1.1, h.2⟩
      · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, hn, hB⟩, rfl⟩
    · rfl
  have hlow := hfib A
  have hall := hfib fun _ ↦ True
  simp only [and_true, ite_true] at hall
  rw [← hlow, ← hall]
  constructor
  · exact card_le_card fun x hx ↦ by
      simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
  · have hsplit := card_filter_add_card_filter_not (s := s.filter (A <| f ·))
      (fun x ↦ f x < N)
    have hhigh : #((s.filter (A <| f ·)).filter fun x ↦ ¬f x < N) +
        #(s.filter fun x ↦ f x < N) ≤ #s := by
      have hd : Disjoint ((s.filter (A <| f ·)).filter fun x ↦ ¬f x < N)
          (s.filter fun x ↦ f x < N) :=
        disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
      rw [← card_union_of_disjoint hd]
      exact card_le_card fun x hx ↦ by
        simp only [mem_union, mem_filter] at hx; rcases hx with h | h <;> [exact h.1.1; exact h.1]
    have heq : (s.filter (A <| f ·)).filter (fun x ↦ f x < N) =
        s.filter fun x ↦ f x < N ∧ A (f x) := by
      rw [filter_filter]; exact filter_congr fun _ _ ↦ and_comm
    rw [heq] at hsplit
    omega

/-- **Transfer of a discrete limit law.** If, for each fixed value `n`, the proportion of the
population with statistic `n` tends to `w n`, and the nonnegative weights `w` sum to `1`, then the
proportion with statistic in any set `A` tends to the sum of the weights over `A`. -/
theorem tendsto_card_filter_div_card_of_atoms {l : Filter ι} (pop : ι → Finset α) (f : α → ℕ)
    {w : ℕ → ℝ} (hw : HasSum w 1) (hw₀ : ∀ n, 0 ≤ w n)
    (hne : ∀ᶠ i in l, (pop i).Nonempty)
    (hatom : ∀ n, Tendsto (fun i ↦ (#((pop i).filter (f · = n)) : ℝ) / #(pop i)) l (𝓝 (w n)))
    (A : ℕ → Prop) [DecidablePred A] :
    Tendsto (fun i ↦ (#((pop i).filter (A <| f ·)) : ℝ) / #(pop i)) l
      (𝓝 (∑' n, if A n then w n else 0)) := by
  set v : ℕ → ℝ := fun n ↦ if A n then w n else 0 with hv
  have hvs : Summable v := Summable.of_nonneg_of_le (fun n ↦ by simp only [hv]; split_ifs <;>
    simp [hw₀]) (fun n ↦ by simp only [hv]; split_ifs <;> simp [hw₀]) hw.summable
  have hpart := hvs.hasSum.tendsto_sum_nat
  have hW := hw.tendsto_sum_nat
  -- The proportion of the atoms below `N` that lie in `A`, and of all atoms below `N`.
  set g : ℕ → ι → ℝ := fun N i ↦
    ∑ n ∈ range N, if A n then (#((pop i).filter (f · = n)) : ℝ) / #(pop i) else 0
  set G : ℕ → ι → ℝ := fun N i ↦ ∑ n ∈ range N, (#((pop i).filter (f · = n)) : ℝ) / #(pop i)
  have hg (N : ℕ) : Tendsto (g N) l (𝓝 (∑ n ∈ range N, v n)) :=
    tendsto_finsetSum _ fun n _ ↦ by
      simp only [hv]; split_ifs
      · exact hatom n
      · exact tendsto_const_nhds
  have hG (N : ℕ) : Tendsto (G N) l (𝓝 (∑ n ∈ range N, w n)) :=
    tendsto_finsetSum _ fun n _ ↦ hatom n
  have hbounds : ∀ᶠ i in l, ∀ N, g N i ≤ (#((pop i).filter (A <| f ·)) : ℝ) / #(pop i) ∧
      (#((pop i).filter (A <| f ·)) : ℝ) / #(pop i) ≤ g N i + (1 - G N i) := by
    filter_upwards [hne] with i hi N
    have hT : (0 : ℝ) < #(pop i) := by exact_mod_cast hi.card_pos
    obtain ⟨h₁, h₂⟩ := card_filter_le_and_le (pop i) f A N
    have h₁' : (∑ n ∈ range N, if A n then (#((pop i).filter (f · = n)) : ℝ) else 0) ≤
        #((pop i).filter (A <| f ·)) := by exact_mod_cast h₁
    have h₂' : (#((pop i).filter (A <| f ·)) : ℝ) + ∑ n ∈ range N, (#((pop i).filter (f · = n)) : ℝ)
        ≤ (∑ n ∈ range N, if A n then (#((pop i).filter (f · = n)) : ℝ) else 0) + #(pop i) := by
      exact_mod_cast h₂
    have hgN : g N i =
        (∑ n ∈ range N, if A n then (#((pop i).filter (f · = n)) : ℝ) else 0) / #(pop i) := by
      simp only [g, sum_div]; exact sum_congr rfl fun n _ ↦ by split_ifs <;> simp
    have hGN : G N i = (∑ n ∈ range N, (#((pop i).filter (f · = n)) : ℝ)) / #(pop i) := by
      simp only [G, sum_div]
    rw [hgN, hGN]
    constructor
    · exact div_le_div_of_nonneg_right h₁' hT.le
    · rw [one_sub_div hT.ne', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hT.le
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := (hpart.eventually (lt_mem_nhds ha)).exists
    filter_upwards [(hg N).eventually (lt_mem_nhds hN), hbounds] with i hi hb
    exact hi.trans_le (hb N).1
  · intro b hb
    have hlim : Tendsto (fun N ↦ ∑ n ∈ range N, v n + (1 - ∑ n ∈ range N, w n)) atTop
        (𝓝 (∑' n, v n + (1 - 1))) := hpart.add (tendsto_const_nhds.sub hW)
    rw [sub_self, add_zero] at hlim
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hb)).exists
    filter_upwards [((hg N).add (tendsto_const_nhds.sub (hG N))).eventually (gt_mem_nhds hN),
      hbounds] with i hi hb'
    exact (hb' N).2.trans_lt hi

end RokickiConstant
