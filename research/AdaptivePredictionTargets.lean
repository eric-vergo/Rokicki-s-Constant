/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PredictionBudgetTargets

/-! # Adaptive tests of rational square classes on eligible prime moduli -/

open Filter Real
open scoped Topology
namespace RokickiConstant.PNT.AdaptivePrediction

/-- A depth bound permits early termination and different subsequent queries on each branch. -/
inductive Tree (Q : Type*) : ℕ → Type _
  | leaf {n : ℕ} (answer : Bool) : Tree Q n
  | query {n : ℕ} (label : Q) (yes no : Tree Q n) : Tree Q (n+1)

/-- Run a tree against a particular set of true answers. -/
def Tree.run {Q : Type*} (sign : Q → Bool) : {n : ℕ} → Tree Q n → Bool
  | _, .leaf answer => answer
  | _, .query label yes no => if sign label then yes.run sign else no.run sign

/-- The rational test reduces its signed numerator and positive denominator separately.
At primes dividing the denominator, division uses the field's zero-inverse convention. -/
noncomputable def rationalSquare (q : ℚˣ) (p : ℕ) : Bool := by
  classical
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    exact decide (IsSquare (((q : ℚ).num : ZMod p) / ((q : ℚ).den : ZMod p)))
  else exact false

/-- Actual proportion of wrong outputs among eligible prime moduli below the cutoff. -/
noncomputable def error {n : ℕ} (t : Tree ℚˣ n) (X : ℕ) : ℝ :=
  (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
    (t.run (fun q ↦ rationalSquare q p) = true ↔ ¬leastNonresidue p % 4 = 3)) X : ℝ) /
    primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X

/-- Sharp optimality among all adaptive trees of at most n signed rational square tests. -/
def sharpAdaptive : Prop := ∀ n : ℕ,
  (∀ t : Tree ℚˣ n, ∀ b < optimalError n, ∀ᶠ X in atTop, b < error t X) ∧
    ∃ t : Tree ℚˣ n, Tendsto (error t) atTop (𝓝 (optimalError n))

end RokickiConstant.PNT.AdaptivePrediction
