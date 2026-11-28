/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.QuarticQuadratic

/-! # Positive splitting patterns suffice for the joint quartic law -/

open Finset
namespace RokickiConstant.QuarticNonresidue

/-- A positive test imposes at most one radical extension and always requires a unit. -/
inductive RadicalTest
  | unit | square | fourth
  deriving DecidableEq

def RadicalTest.holds (r : RadicalTest) (P q : ℕ) : Prop :=
  (¬ P ∣ q) ∧ match r with
    | .unit => True
    | .square => ∃ a : ZMod P, a^2 = q
    | .fourth => ∃ a : ZMod P, a^4 = q

noncomputable def RadicalTest.weight : RadicalTest → ℝ
  | .unit => 1
  | .square => 1/2
  | .fourth => 1/4

/-- Positive intersections only. A square (fourth) condition halves (quarters) the
relative density. The free positions retain their finite unit exceptions. -/
def PositiveSplittingLaw : Prop := ∀ (n : ℕ) (r : Fin n → RadicalTest),
  HasDensity (fun P ↦ ∀ i : Fin n, (r i).holds P (oddPrime i)) (∏ i, (r i).weight)

private def largeTest : Status → RadicalTest
  | .fourth => .fourth
  | .squareOnly => .square
  | .nonsquare => .unit

private def smallTest : Status → RadicalTest
  | .fourth => .fourth
  | .squareOnly => .fourth
  | .nonsquare => .square

private theorem nested (s : Status) (P q : ℕ) :
    (smallTest s).holds P q → (largeTest s).holds P q := by
  cases s with
  | fourth => exact id
  | nonsquare => exact fun h ↦ ⟨h.1,trivial⟩
  | squareOnly =>
    rintro ⟨hu,a,ha⟩
    exact ⟨hu,a^2,by simpa [← pow_mul] using ha⟩

private theorem diff_iff {s : Status} (h : s ≠ .fourth) (P q : ℕ) :
    HasStatus P q s ↔ (largeTest s).holds P q ∧ ¬ (smallTest s).holds P q := by
  cases s <;> simp_all [HasStatus, RadicalTest.holds, largeTest, smallTest] <;> tauto

private noncomputable def weight (s : Status) : ℝ := if s = .nonsquare then 1/2 else 1/4

private theorem difference {s : Status} (h : s ≠ .fourth) :
    weight s = (largeTest s).weight - (smallTest s).weight := by
  cases s <;> norm_num [weight, largeTest, smallTest, RadicalTest.weight] at * <;> decide

private def mixed {n : ℕ} (I : Finset (Fin n)) (s : Fin n → Status)
    (r : Fin n → RadicalTest) (P : ℕ) : Prop :=
  ∀ i, if i ∈ I then HasStatus P (oddPrime i) (s i) else (r i).holds P (oddPrime i)

private noncomputable def mixedWeight {n : ℕ} (I : Finset (Fin n)) (s : Fin n → Status)
    (r : Fin n → RadicalTest) : ℝ :=
  ∏ i, if i ∈ I then weight (s i) else (r i).weight

private theorem splitCoordinate {n : ℕ} {i : Fin n} {I : Finset (Fin n)} (_hi : i ∉ I)
    (s : Fin n → Status) (r : Fin n → RadicalTest) (P : ℕ) :
    mixed (insert i I) s r P ↔ HasStatus P (oddPrime i) (s i) ∧
      ∀ j, j ≠ i → (if j ∈ I then HasStatus P (oddPrime j) (s j) else (r j).holds P (oddPrime j)) := by
  constructor
  · intro h
    exact ⟨by simpa [mixed] using h i, fun j hj ↦ by simpa [mixed,hj] using h j⟩
  · rintro ⟨h,hj⟩ j
    by_cases he : j = i
    · simpa [he] using h
    · simpa [he] using hj j he

private theorem updateCoordinate {n : ℕ} {i : Fin n} {I : Finset (Fin n)} (hi : i ∉ I)
    (s : Fin n → Status) (r : Fin n → RadicalTest) (u : RadicalTest) (P : ℕ) :
    mixed I s (Function.update r i u) P ↔ u.holds P (oddPrime i) ∧
      ∀ j, j ≠ i → (if j ∈ I then HasStatus P (oddPrime j) (s j) else (r j).holds P (oddPrime j)) := by
  constructor
  · intro h
    exact ⟨by simpa [mixed,hi] using h i,
      fun j hj ↦ by simpa [mixed,Function.update_of_ne hj] using h j⟩
  · rintro ⟨h,hj⟩ j
    by_cases he : j = i
    · simpa [he,hi] using h
    · simpa [Function.update_of_ne he] using hj j he

private theorem coordinateWeight {n : ℕ} {i : Fin n} {I : Finset (Fin n)} (hi : i ∉ I)
    (s : Fin n → Status) (r : Fin n → RadicalTest) :
    ∃ c : ℝ, mixedWeight (insert i I) s r = c * weight (s i) ∧
      ∀ u, mixedWeight I s (Function.update r i u) = c * u.weight := by
  let c := ∏ j ∈ univ.erase i, if j ∈ I then weight (s j) else (r j).weight
  refine ⟨c, ?_, ?_⟩
  · unfold mixedWeight
    rw [← prod_erase_mul _ _ (mem_univ i)]
    simp only [mem_insert_self, ite_true]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  · intro u
    unfold mixedWeight
    rw [← prod_erase_mul _ _ (mem_univ i)]
    simp only [hi, ite_false, Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [Function.update_of_ne (mem_erase.mp hj).1]

/-- Complete splitting densities for positive conditions yield all mixed failure cylinders. -/
theorem finiteSplittingLaw_of_positive (H : PositiveSplittingLaw) : FiniteSplittingLaw := by
  intro n s
  have hI (I : Finset (Fin n)) (r : Fin n → RadicalTest) :
      HasDensity (mixed I s r) (mixedWeight I s r) := by
    induction I using Finset.induction_on generalizing r with
    | empty =>
      unfold mixed mixedWeight
      simpa using H n r
    | @insert i I hi ih =>
      obtain ⟨c,hc,hupd⟩ := coordinateWeight hi s r
      by_cases he : s i = .fourth
      · have U := ih (Function.update r i .fourth)
        convert U using 1
        · ext P
          rw [splitCoordinate hi, updateCoordinate hi, he]
          rfl
        · rw [hc,hupd,he]
          rfl
      · have L := ih (Function.update r i (largeTest (s i)))
        have S := ih (Function.update r i (smallTest (s i)))
        have sub (P) : mixed I s (Function.update r i (smallTest (s i))) P →
            mixed I s (Function.update r i (largeTest (s i))) P := by
          rw [updateCoordinate hi, updateCoordinate hi]
          exact fun h ↦ ⟨nested _ _ _ h.1,h.2⟩
        have D := density_diff sub L S
        convert D using 1
        · ext P
          rw [splitCoordinate hi, diff_iff he, updateCoordinate hi, updateCoordinate hi]
          tauto
        · rw [hc,hupd,hupd,difference he,mul_sub]
  have hh := hI univ (fun _ ↦ .unit)
  change HasDensity (fun P ↦ mixed univ s (fun _ ↦ .unit) P) _ at hh
  simpa only [mixed, mixedWeight, mem_univ, ite_true, weight] using hh

end RokickiConstant.QuarticNonresidue
