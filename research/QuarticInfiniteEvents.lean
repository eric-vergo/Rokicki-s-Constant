/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.QuarticCoincidence

/-! # Infinite unions of quartic coincidence events -/

set_option maxHeartbeats 1000000

open Filter Finset
open scoped Topology

namespace RokickiConstant.QuarticNonresidue

private theorem count_le {A B : ℕ → Prop} (h : ∀ P, A P → B P) (X : ℕ) :
    count A X ≤ count B X := by
  classical
  apply card_le_card
  intro P hP
  obtain ⟨hx, he, ha⟩ := mem_filter.mp hP
  exact mem_filter.mpr ⟨hx, he, h P ha⟩

private theorem count_or {A B : ℕ → Prop} (X : ℕ) :
    count (fun P ↦ A P ∨ B P) X ≤ count A X + count B X := by
  classical
  unfold count
  calc
    _ = (((range X).filter (fun p ↦ Eligible p ∧ A p)) ∪
        ((range X).filter (fun p ↦ Eligible p ∧ B p))).card := by
      congr 1
      ext p
      simp only [mem_filter, mem_union]
      tauto
    _ ≤ _ := card_union_le _ _

theorem density_or {A B : ℕ → Prop} {a b : ℝ}
    (h : ∀ P, A P → B P → False) (ha : HasDensity A a) (hb : HasDensity B b) :
    HasDensity (fun P ↦ A P ∨ B P) (a+b) := by
  classical
  apply (ha.add hb).congr'
  filter_upwards with X
  rw [← add_div, ← Nat.cast_add]
  congr 2
  unfold count
  rw [← card_union_of_disjoint (s := (range X).filter (fun P ↦ Eligible P ∧ A P))
    (t := (range X).filter (fun P ↦ Eligible P ∧ B P)) (disjoint_left.mpr
      fun P hp hq ↦ h P (mem_filter.mp hp).2.2 (mem_filter.mp hq).2.2)]
  congr 1
  ext p
  simp only [mem_filter, mem_union]
  tauto

private def survives (N P : ℕ) := ∀ i : Fin N, HasStatus P (oddPrime i) .fourth

private theorem before {t P i : ℕ} (h : coincidenceAt t P) (hi : i < t) :
    HasStatus P (oddPrime i) .fourth := by
  simpa [show (⟨i, by omega⟩ : Fin (t+1)) ≠ Fin.last t from fun e ↦
    (Nat.ne_of_lt hi) (congrArg Fin.val e)] using h ⟨i, by omega⟩

private theorem exclusive {r t P : ℕ} (hr : coincidenceAt r P) (ht : coincidenceAt t P)
    (hlt : r < t) : False := by
  have hb := before ht hlt
  have he : HasStatus P (oddPrime r) .nonsquare := by simpa using hr (Fin.last r)
  obtain ⟨a, ha⟩ := hb.2
  exact he.2 ⟨a^2, by simpa [← pow_mul] using ha⟩

private def finiteHead (atom : ℕ → ℕ → Prop) (A : ℕ → Prop) (N P : ℕ) :=
  ∃ t < N, A t ∧ atom t P

private theorem finiteHead_density {atom : ℕ → ℕ → Prop} {mass : ℕ → ℝ}
    (disj : ∀ {r t P}, atom r P → atom t P → r < t → False)
    (atoms : ∀ t, HasDensity (atom t) (mass t)) (A : ℕ → Prop) [DecidablePred A] (N : ℕ) :
    HasDensity (finiteHead atom A N) (∑ t ∈ range N, if A t then mass t else 0) := by
  classical
  induction N with
  | zero =>
    simp [HasDensity, finiteHead, count]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hA : A N
    · simp only [ite_eq_left hA]
      have H := density_or (A := finiteHead atom A N) (B := atom N)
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
    · simp only [ite_eq_right hA, add_zero]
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
    (atoms : ∀ t, HasDensity (atom t) (mass t))
    (tails : ∀ N, HasDensity (survivor N) (error N))
    (lim : Filter.Tendsto error atTop (𝓝 0))
    (positive : ∀ t, 0 ≤ mass t) (summable : Summable mass)
    (A : ℕ → Prop) [DecidablePred A] :
    HasDensity (fun P ↦ ∃ t, A t ∧ atom t P) (∑' t, if A t then mass t else 0) := by
  let w : ℕ → ℝ := fun t ↦ if A t then mass t else 0
  have hs : Summable w := Summable.of_nonneg_of_le (g := w)
    (fun i ↦ by unfold w; split <;> simp [positive])
    (fun i ↦ by unfold w; split <;> simp [positive]) summable
  let E := fun P ↦ ∃ t, A t ∧ atom t P
  change Tendsto (fun X ↦ (count E X : ℝ) / count (fun _ ↦ True) X) atTop (𝓝 (∑' t, w t))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨N,hN⟩ := (hs.hasSum.tendsto_sum_nat.eventually_const_lt ha).exists
    filter_upwards [(finiteHead_density (atom := atom) (mass := mass) (@disj) atoms A N).eventually_const_lt hN] with X hx
    apply hx.trans_le
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast count_le (A := finiteHead atom A N) (B := E) (fun _ ⟨t,_,hc⟩ ↦ ⟨t,hc⟩) X
  · intro b hb
    have hlim := hs.hasSum.tendsto_sum_nat.add lim
    rw [add_zero] at hlim
    obtain ⟨N,hN⟩ := (hlim.eventually_lt_const hb).exists
    have hS := tails N
    filter_upwards [((finiteHead_density (atom := atom) (mass := mass) (@disj) atoms A N).add hS).eventually_lt_const hN] with X hx
    apply lt_of_le_of_lt _ hx
    rw [← add_div, ← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (count_le (A := E) (B := fun P ↦ finiteHead atom A N P ∨ survivor N P)
      (by
        rintro P ⟨t,ha,hc⟩
        by_cases ht : t < N
        · exact Or.inl ⟨t,ht,ha,hc⟩
        · exact Or.inr (pending (by omega) hc)) X).trans (count_or X)

/-- Conditional density of coincidences in an arbitrary set of odd-prime ranks. -/
theorem coincidence_density (h : FiniteSplittingLaw) (A : ℕ → Prop) [DecidablePred A] :
    HasDensity (fun P ↦ ∃ t, A t ∧ coincidenceAt t P)
      (∑' t, if A t then (1/4 : ℝ)^t*(1/2) else 0) := by
  apply density_rank_union (atom := coincidenceAt) (mass := fun t ↦ (1/4 : ℝ)^t*(1/2)) (survivor := survives) (error := fun N ↦ (1/4 : ℝ)^N)
    (fun hr ht hlt ↦ exclusive hr ht hlt) (fun hN hc i ↦ before hc (i.isLt.trans_le hN))
    (coincidenceAt_density h)
  · intro N
    unfold survives
    simpa [HasDensity] using h N (fun _ ↦ .fourth)
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro t
    positivity
  · exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right _

/-- The coincidence of the two first failures has conditional relative density two thirds. -/
theorem total_coincidence_density (h : FiniteSplittingLaw) :
    HasDensity (fun P ↦ ∃ t, coincidenceAt t P) (2/3) := by
  have H := coincidence_density h (fun _ ↦ True)
  simp only [true_and, ite_true, tsum_mul_right, tsum_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)] at H
  convert H using 1
  norm_num

end RokickiConstant.QuarticNonresidue
