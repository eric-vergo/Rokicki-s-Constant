/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.Defs

/-! # Relative densities of countable families with vanishing residual mass -/

open Filter Finset
open scoped Topology

namespace RokickiConstant.RelativePrimeDensity

variable (base : ℕ → Prop)

/-- Number of eligible moduli below a strict cutoff satisfying an event. -/
noncomputable def count (A : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact ((range X).filter (fun P ↦ base P ∧ A P)).card

/-- Natural density relative to the selected population. -/
def HasDensity (A : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (fun X ↦ (count base A X : ℝ) / count base (fun _ ↦ True) X) atTop (𝓝 d)

private theorem count_le {A B : ℕ → Prop} (h : ∀ P, A P → B P) (X : ℕ) :
    count base A X ≤ count base B X := by
  classical
  apply card_le_card
  intro P hP
  obtain ⟨hx, he, ha⟩ := mem_filter.mp hP
  exact mem_filter.mpr ⟨hx, he, h P ha⟩

private theorem count_or {A B : ℕ → Prop} (X : ℕ) :
    count base (fun P ↦ A P ∨ B P) X ≤ count base A X + count base B X := by
  classical
  unfold count
  calc
    _ = (((range X).filter (fun p ↦ base p ∧ A p)) ∪
        ((range X).filter (fun p ↦ base p ∧ B p))).card := by
      congr 1
      ext p
      simp only [mem_filter, mem_union]
      tauto
    _ ≤ _ := card_union_le _ _

theorem density_or {A B : ℕ → Prop} {a b : ℝ}
    (h : ∀ P, A P → B P → False) (ha : HasDensity base A a) (hb : HasDensity base B b) :
    HasDensity base (fun P ↦ A P ∨ B P) (a+b) := by
  classical
  apply (ha.add hb).congr'
  filter_upwards with X
  rw [← add_div, ← Nat.cast_add]
  congr 2
  unfold count
  rw [← card_union_of_disjoint (s := (range X).filter (fun P ↦ base P ∧ A P))
    (t := (range X).filter (fun P ↦ base P ∧ B P)) (disjoint_left.mpr
      fun P hp hq ↦ h P (mem_filter.mp hp).2.2 (mem_filter.mp hq).2.2)]
  congr 1
  ext p
  simp only [mem_filter, mem_union]
  tauto

private def finiteHead (atom : ℕ → ℕ → Prop) (A : ℕ → Prop) (N P : ℕ) :=
  ∃ t < N, A t ∧ atom t P

private theorem finiteHead_density {atom : ℕ → ℕ → Prop} {mass : ℕ → ℝ}
    (disj : ∀ {r t P}, atom r P → atom t P → r < t → False)
    (atoms : ∀ t, HasDensity base (atom t) (mass t)) (A : ℕ → Prop) [DecidablePred A] (N : ℕ) :
    HasDensity base (finiteHead atom A N) (∑ t ∈ range N, if A t then mass t else 0) := by
  classical
  induction N with
  | zero =>
    simp [HasDensity, finiteHead, count]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hA : A N
    · simp only [hA, ite_true]
      have H := density_or base (A := finiteHead atom A N) (B := atom N)
        (fun _ ⟨t,ht,_,hc⟩ hN ↦ disj hc hN ht) ih (atoms N)
      convert H using 1
      ext P
      constructor
      · rintro ⟨t,ht,ha,hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with e | rfl
        · exact Or.inl ⟨t,e,ha,hc⟩
        · exact Or.inr hc
      · rintro (⟨t,ht,ha,hc⟩ | hc)
        · exact ⟨t,by omega,ha,hc⟩
        · exact ⟨N,by omega,hA,hc⟩
    · simp only [hA, ite_false, add_zero]
      convert ih using 1
      ext P
      constructor
      · rintro ⟨t,ht,ha,hc⟩
        exact ⟨t,by by_contra! e; exact hA (by rwa [show N = t by omega]),ha,hc⟩
      · rintro ⟨t,ht,ha,hc⟩
        exact ⟨t,by omega,ha,hc⟩

/-- Transfer disjoint rank events with a common vanishing bound for the untested tail. -/
theorem density_rank_union {atom survivor : ℕ → ℕ → Prop} {mass error : ℕ → ℝ}
    (disj : ∀ {r t P}, atom r P → atom t P → r < t → False)
    (pending : ∀ {N t P}, N ≤ t → atom t P → survivor N P)
    (atoms : ∀ t, HasDensity base (atom t) (mass t))
    (tails : ∀ N, HasDensity base (survivor N) (error N))
    (lim : Filter.Tendsto error atTop (𝓝 0))
    (positive : ∀ t, 0 ≤ mass t) (summable : Summable mass)
    (A : ℕ → Prop) [DecidablePred A] :
    HasDensity base (fun P ↦ ∃ t, A t ∧ atom t P) (∑' t, if A t then mass t else 0) := by
  let w : ℕ → ℝ := fun t ↦ if A t then mass t else 0
  have hs : Summable w := Summable.of_nonneg_of_le (g := w)
    (fun i ↦ by unfold w; split <;> simp [positive])
    (fun i ↦ by unfold w; split <;> simp [positive]) summable
  let E := fun P ↦ ∃ t, A t ∧ atom t P
  change Tendsto (fun X ↦ (count base E X : ℝ) / count base (fun _ ↦ True) X) atTop (𝓝 (∑' t, w t))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨N,hN⟩ := (hs.hasSum.tendsto_sum_nat.eventually_const_lt ha).exists
    filter_upwards [(finiteHead_density base (atom := atom) (mass := mass) (@disj) atoms A N).eventually_const_lt hN] with X hx
    apply hx.trans_le
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast count_le base (A := finiteHead atom A N) (B := E) (fun _ ⟨t,_,hc⟩ ↦ ⟨t,hc⟩) X
  · intro b hb
    have hlim := hs.hasSum.tendsto_sum_nat.add lim
    rw [add_zero] at hlim
    obtain ⟨N,hN⟩ := (hlim.eventually_lt_const hb).exists
    have hS := tails N
    filter_upwards [((finiteHead_density base (atom := atom) (mass := mass) (@disj) atoms A N).add hS).eventually_lt_const hN] with X hx
    apply lt_of_le_of_lt _ hx
    rw [← add_div, ← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (count_le base (A := E) (B := fun P ↦ finiteHead atom A N P ∨ survivor N P)
      (by
        rintro P ⟨t,ha,hc⟩
        by_cases ht : t < N
        · exact Or.inl ⟨t,ht,ha,hc⟩
        · exact Or.inr (pending (by omega) hc)) X).trans (count_or base X)


theorem density_diff {A B : ℕ → Prop} {a b : ℝ} (sub : ∀ P, B P → A P)
    (ha : HasDensity base A a) (hb : HasDensity base B b) :
    HasDensity base (fun P ↦ A P ∧ ¬ B P) (a-b) := by
  classical
  apply (ha.sub hb).congr'
  filter_upwards with X
  rw [← sub_div]
  congr 1
  apply sub_eq_of_eq_add
  norm_cast
  unfold count
  have hh := card_filter_add_card_filter_not (s := (range X).filter (fun P ↦ base P ∧ A P)) B
  rw [← hh, add_comm]
  congr 1 <;> congr 1 <;> ext p <;> simp only [mem_filter] <;> grind

end RokickiConstant.RelativePrimeDensity
