/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PredictionModulusTargets
import RokickiConstantPNT.LeastNonresiduePrediction

/-! # The price in modulus size of predicting the least nonresidue -/

open Filter Finset Real
open scoped Topology

namespace RokickiConstant.PNT.ModulusTargets

/-- Smallest modulus determining the first `N` odd-prime signs on eligible primes. -/
noncomputable def modulusCost (N : ℕ) : ℕ :=
  if N = 0 then 1 else 4 * ∏ k ∈ range N, oddPrime k

/-- The sharp disagreement when every modulus from one through `B` is available. -/
def sharpBelow (B : ℕ) (e : ℝ) : Prop :=
  (∀ m, 0 < m → m ≤ B → ∀ G : ℕ → Prop, ∀ b < e, ∀ᶠ X in atTop, b < disagreement m G X) ∧
    ∃ m, 0 < m ∧ m ≤ B ∧ ∃ G : ℕ → Prop, Tendsto (disagreement m G) atTop (𝓝 e)

/-- The largest affordable prefix attains the sharp error over all moduli in the budget. -/
def exactBudgetFrontier : Prop := ∀ B : ℕ, 0 < B → ∃ N : ℕ,
  modulusCost N ≤ B ∧ B < modulusCost (N + 1) ∧ sharpBelow B (optimalError N)

/-- Natural logarithms measure the scale of the optimal disagreement. -/
def logarithmicBudgetRate : Prop := ∀ e : ℕ → ℝ, (∀ B : ℕ, 0 < B → sharpBelow B (e B)) →
  Tendsto (fun B : ℕ ↦ -log (e B) * log (log B) / log B) atTop (𝓝 (log 2))

end RokickiConstant.PNT.ModulusTargets
