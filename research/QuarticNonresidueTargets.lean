/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstantPNT.LeastNonresidue

/-! # Joint quadratic and quartic tests over the same eligible prime moduli -/

open Filter
open scoped Topology

namespace RokickiConstant.QuarticNonresidue

/-- Relative population for both least-nonresidue tests. -/
def Eligible (P : ℕ) : Prop :=
  P.Prime ∧ P % 4 = 1 ∧ ∃ a : ZMod P, a ^ 4 = 2

/-- The three classes invariant under a change of quartic character. -/
inductive Status
  | fourth | squareOnly | nonsquare
  deriving DecidableEq

/-- Failure of a unit test at the modulus itself is excluded from every cylinder. -/
def HasStatus (P q : ℕ) (s : Status) : Prop :=
  (¬ P ∣ q) ∧ match s with
    | .fourth => ∃ a : ZMod P, a ^ 4 = q
    | .squareOnly => (∃ a : ZMod P, a ^ 2 = q) ∧ ¬ ∃ a : ZMod P, a ^ 4 = q
    | .nonsquare => ¬ ∃ a : ZMod P, a ^ 2 = q

/-- Number of eligible moduli strictly below the cutoff satisfying a predicate. -/
noncomputable def count (A : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range X).filter (fun P ↦ Eligible P ∧ A P)).card

/-- Density conditional on quartic eligibility, using the same denominator throughout. -/
def HasDensity (A : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (fun X ↦ (count A X : ℝ) / count (fun _ ↦ True) X) atTop (𝓝 d)

/-- Finite joint splitting input. The split base field is obtained by adjoining a fourth
root of two to the Gaussian rationals. The nonsquare predicate combines two exponents. -/
def FiniteSplittingLaw : Prop :=
  ∀ (n : ℕ) (s : Fin n → Status), HasDensity
    (fun P ↦ ∀ i : Fin n, HasStatus P (oddPrime i) (s i))
    (∏ i, if s i = .nonsquare then (1 / 2 : ℝ) else 1 / 4)

end RokickiConstant.QuarticNonresidue
