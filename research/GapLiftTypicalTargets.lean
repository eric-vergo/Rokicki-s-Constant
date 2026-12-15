/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftCompositeTargets
import research.GapLiftSharpTargets

/-! # Prime-valued changes are negligible on the critical edit scale -/

open Filter Finset Real MeasureTheory
namespace RokickiConstant.GapModel

/-- On the constructed sequences every term is at least two. -/
noncomputable def nonprimeCount (x : ℕ → ℕ) (n : ℕ) :=
  ((Ico n (2*n)).filter fun i ↦ ¬(x i).Prime).card

def primeEditsNegligible (x : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, primeEdits x n * log (log n) ≤ ε*n

/-- Uniformly across targets of the same plan. The lower rate for composite
entries only concerns typical targets, not individual rationals. -/
def typicalCompositeLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ P : LiftPlan M N, ∃ a b : ℝ, a < b ∧
    (∀ y ∈ Set.Icc a b, ∃ d : ℕ → ℕ, (∀ i, d i ≤ 1) ∧ HasSum (term (P.output d)) y) ∧
    (∀ d : ℕ → ℕ, (∀ i, d i ≤ 1) → primeEditsNegligible (P.output d) ∧
      ∀ c : ℝ, log 2 < c → ∀ᶠ n in atTop,
        nonprimeCount (P.output d) n * log (log n) ≤ c*n) ∧
    ∀ᵐ y : ℝ ∂volume, ∀ d : ℕ → ℕ, (∀ i, d i ≤ 1) → HasSum (term (P.output d)) y →
      ∀ c : ℝ, c < log 2 → ∃ᶠ n in atTop,
        c*n < nonprimeCount (P.output d) n * log (log n)

end RokickiConstant.GapModel
