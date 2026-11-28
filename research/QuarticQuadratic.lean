/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.QuarticInfiniteEvents

/-! # The first nonsquare in the quartic-eligible population -/

open Filter Finset
open scoped Topology
namespace RokickiConstant.QuarticNonresidue

private theorem density_finite_union {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (E : ι → ℕ → Prop) (w : ι → ℝ)
    (disj : ∀ i j, i ≠ j → ∀ P, E i P → E j P → False)
    (H : ∀ i, HasDensity (E i) (w i)) :
    HasDensity (fun P ↦ ∃ i ∈ s, E i P) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simp [HasDensity, count]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have h := density_or (A := E i) (B := fun P ↦ ∃ j ∈ s, E j P)
      (fun P hp ⟨j,hj,hq⟩ ↦ disj i j (fun e ↦ hi (e ▸ hj)) P hp hq) (H i) ih
    convert h using 1
    ext P
    simp

private def squareStatus (b : Bool) : Status := if b then .squareOnly else .fourth

private theorem incompatible {P q : ℕ} {a b : Bool}
    (ha : HasStatus P q (squareStatus a)) (hb : HasStatus P q (squareStatus b)) (hne : a ≠ b) :
    False := by
  cases a <;> cases b <;> simp_all [squareStatus, HasStatus]

private def squarePrefix (n : ℕ) (v : Fin n → Bool) (P : ℕ) : Prop :=
  ∀ i : Fin n, HasStatus P (oddPrime i) (squareStatus (v i))

private theorem prefix_disjoint {n : ℕ} {v w : Fin n → Bool} (hne : v ≠ w)
    {P : ℕ} (hv : squarePrefix n v P) (hw : squarePrefix n w P) : False := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact incompatible (hv i) (hw i) hi

/-- The preceding odd primes are square units and the prime of rank n is a nonsquare. -/
def quadraticAt (n P : ℕ) : Prop :=
  (∃ v, squarePrefix n v P) ∧ HasStatus P (oddPrime n) .nonsquare

private theorem square_prefix_density (h : FiniteSplittingLaw) (n : ℕ) :
    HasDensity (fun P ↦ ∃ v, squarePrefix n v P) ((1/2 : ℝ)^n) := by
  classical
  have H (v : Fin n → Bool) : HasDensity (squarePrefix n v) ((1/4 : ℝ)^n) := by
    have hw (i : Fin n) : squareStatus (v i) ≠ .nonsquare := by cases v i <;> decide
    unfold squarePrefix
    simpa [hw] using h n (fun i ↦ squareStatus (v i))
  have U := density_finite_union univ (squarePrefix n) (fun _ ↦ (1/4 : ℝ)^n)
    (fun _ _ e _ a b ↦ prefix_disjoint e a b) H
  simp only [mem_univ, true_and, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_pow] at U
  convert U using 1
  norm_num

private theorem quadraticAt_density (h : FiniteSplittingLaw) (n : ℕ) :
    HasDensity (quadraticAt n) ((1/2 : ℝ)^n*(1/2)) := by
  classical
  let C := fun (v : Fin n → Bool) P ↦ squarePrefix n v P ∧ HasStatus P (oddPrime n) .nonsquare
  have H (v : Fin n → Bool) : HasDensity (C v) ((1/4 : ℝ)^n*(1/2)) := by
    let s : Fin (n+1) → Status := Fin.lastCases .nonsquare (fun i ↦ squareStatus (v i))
    have hw (i : Fin n) : squareStatus (v i) ≠ .nonsquare := by cases v i <;> decide
    have U := h (n+1) s
    rw [Fin.prod_univ_castSucc] at U
    simp only [s, Fin.lastCases_castSucc, Fin.lastCases_last, hw, ite_false, ite_true,
      prod_const, card_univ, Fintype.card_fin] at U
    convert U using 1
    ext P
    change (_ ∧ _) ↔ ∀ i : Fin (n+1), _
    rw [Fin.forall_fin_succ']
    simp [squarePrefix, and_comm]
  have U := density_finite_union univ C (fun _ ↦ (1/4 : ℝ)^n*(1/2))
    (fun _ _ e _ a b ↦ prefix_disjoint e a.1 b.1) H
  simp only [mem_univ, true_and, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← mul_pow] at U
  convert U using 1
  · ext P
    simp [quadraticAt, C, exists_and_right]
  · norm_num

private theorem squarePrefix_isSquare {n P : ℕ} {v : Fin n → Bool} (hv : squarePrefix n v P)
    (i : Fin n) : ∃ a : ZMod P, a^2 = oddPrime i := by
  have h := hv i
  cases e : v i with
  | false =>
    rw [e] at h
    obtain ⟨a,ha⟩ := h.2
    exact ⟨a^2, by simpa [← pow_mul] using ha⟩
  | true =>
    rw [e] at h
    exact h.2.1

/-- Literal square tests for the prefix of a quadratic rank event. -/
theorem quadraticAt_iff (t P : ℕ) : quadraticAt t P ↔
    (∀ i : Fin t, (¬ P ∣ oddPrime i) ∧ ∃ a : ZMod P, a^2 = oddPrime i) ∧
    HasStatus P (oddPrime t) .nonsquare := by
  classical
  constructor
  · rintro ⟨⟨v,hv⟩,h⟩
    exact ⟨fun i ↦ ⟨(hv i).1,squarePrefix_isSquare hv i⟩,h⟩
  · rintro ⟨hs,h⟩
    refine ⟨⟨fun i ↦ decide (¬ ∃ a : ZMod P, a^4 = oddPrime i),?_⟩,h⟩
    intro i
    by_cases he : ∃ a : ZMod P, a^4 = oddPrime i
    · simpa [he,squareStatus,HasStatus] using (hs i).1
    · simpa [he,squareStatus,HasStatus] using hs i

/-- Quadratic failures on the very same eligible population have the binary rank law. -/
theorem quadratic_density (h : FiniteSplittingLaw) (A : ℕ → Prop) [DecidablePred A] :
    HasDensity (fun P ↦ ∃ t, A t ∧ quadraticAt t P)
      (∑' t, if A t then (1/2 : ℝ)^t*(1/2) else 0) := by
  apply density_rank_union (atom := quadraticAt) (mass := fun t ↦ (1/2 : ℝ)^t*(1/2))
    (survivor := fun n P ↦ ∃ v, squarePrefix n v P) (error := fun n ↦ (1/2 : ℝ)^n)
  · intro r t P hr ht hlt
    obtain ⟨v,hv⟩ := ht.1
    exact hr.2.2 (squarePrefix_isSquare hv ⟨r,hlt⟩)
  · intro N t P hN ht
    obtain ⟨v,hv⟩ := ht.1
    exact ⟨fun i ↦ v (Fin.castLE hN i),fun i ↦ hv (Fin.castLE hN i)⟩
  · exact quadraticAt_density h
  · exact square_prefix_density h
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro t
    positivity
  · exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _

private theorem coincidence_quadratic {t P : ℕ} (h : coincidenceAt t P) :
    quadraticAt t P := by
  refine ⟨⟨fun _ ↦ false, fun i ↦ ?_⟩, ?_⟩
  · simpa [squareStatus, show i.castSucc ≠ Fin.last t from Fin.castSucc_ne_last i] using h i.castSucc
  · simpa using h (Fin.last t)

theorem density_diff {A B : ℕ → Prop} {a b : ℝ} (sub : ∀ P, B P → A P)
    (ha : HasDensity A a) (hb : HasDensity B b) :
    HasDensity (fun P ↦ A P ∧ ¬ B P) (a-b) := by
  classical
  apply (ha.sub hb).congr'
  filter_upwards with X
  rw [← sub_div]
  congr 1
  apply sub_eq_of_eq_add
  norm_cast
  unfold count
  have hh := card_filter_add_card_filter_not (s := (range X).filter (fun P ↦ Eligible P ∧ A P)) B
  rw [← hh, add_comm]
  congr 1 <;> congr 1 <;> ext p <;> simp only [mem_filter] <;> grind

/-- All ranks for which the first nonsquare belongs to A and the first failures coincide. -/
def joint (A : ℕ → Prop) (P : ℕ) : Prop := ∃ t, A t ∧ coincidenceAt t P

/-- Among eligible moduli whose first failures differ, the unnormalized mass of class A. -/
theorem distinct_class_density (h : FiniteSplittingLaw) (A : ℕ → Prop) [DecidablePred A] :
    HasDensity (fun P ↦ (∃ t, A t ∧ quadraticAt t P) ∧ ¬ joint A P)
      ((∑' t, if A t then (1/2 : ℝ)^t*(1/2) else 0) -
       (∑' t, if A t then (1/4 : ℝ)^t*(1/2) else 0)) :=
  density_diff (fun _ ⟨t,ha,hc⟩ ↦ ⟨t,ha,coincidence_quadratic hc⟩)
    (quadratic_density h A) (coincidence_density h A)

/-- Moduli with a first quadratic failure distinct from the first quartic failure. -/
def distinctFailures (P : ℕ) := (∃ t, quadraticAt t P) ∧ ¬ ∃ t, coincidenceAt t P

theorem distinctFailures_density (h : FiniteSplittingLaw) : HasDensity distinctFailures (1/3) := by
  have H := distinct_class_density h (fun _ ↦ True)
  simp only [true_and, ite_true, tsum_mul_right, tsum_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num), tsum_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num), joint] at H
  convert H using 1
  · rfl
  · norm_num

/-- Conditioning on distinct failures multiplies the difference of the two class masses by three. -/
theorem distinct_conditional_density (h : FiniteSplittingLaw) (A : ℕ → Prop) [DecidablePred A] :
    Tendsto (fun X ↦ (count (fun P ↦ (∃ t, A t ∧ quadraticAt t P) ∧ ¬ joint A P) X : ℝ) /
        count distinctFailures X) atTop (𝓝 (3 *
      ((∑' t, if A t then (1/2 : ℝ)^t*(1/2) else 0) -
       (∑' t, if A t then (1/4 : ℝ)^t*(1/2) else 0)))) := by
  have hd := distinctFailures_density h
  have H := (distinct_class_density h A).div hd (by norm_num)
  rw [show ∀ x : ℝ, 3*x = x/(1/3) by intro x; ring]
  apply H.congr'
  filter_upwards [hd.eventually_const_lt (by norm_num : (0:ℝ) < 1/3)] with X hX
  have hT : (count (fun _ ↦ True) X : ℝ) ≠ 0 := by
    intro e
    change 0 < (_ : ℝ) / count (fun _ ↦ True) X at hX
    simp [e] at hX
  exact div_div_div_cancel_right₀ hT _ _

/-- When a rank class contains the first nonsquare, excluding coincidences in that class
is equivalent to excluding all coincidences. -/
theorem strict_class_iff (A : ℕ → Prop) (P : ℕ) :
    ((∃ t, A t ∧ quadraticAt t P) ∧ ¬ joint A P) ↔
    ((∃ t, A t ∧ quadraticAt t P) ∧ distinctFailures P) := by
  have unique {r t : ℕ} (hr : quadraticAt r P) (ht : quadraticAt t P) : r = t := by
    have excl {a b : ℕ} (ha : quadraticAt a P) (hb : quadraticAt b P) (hlt : a < b) : False := by
      obtain ⟨v,hv⟩ := hb.1
      exact ha.2.2 (squarePrefix_isSquare hv ⟨a,hlt⟩)
    exact le_antisymm (le_of_not_gt (excl ht hr)) (le_of_not_gt (excl hr ht))
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨t,ha,ht⟩ := H
    refine ⟨⟨t,ha,ht⟩,⟨t,ht⟩,?_⟩
    rintro ⟨r,hr⟩
    exact h ⟨r,unique ht (coincidence_quadratic hr) ▸ ha,hr⟩
  · rintro ⟨H,_,hne⟩
    exact ⟨H,fun ⟨t,_,hc⟩ ↦ hne ⟨t,hc⟩⟩

end RokickiConstant.QuarticNonresidue
