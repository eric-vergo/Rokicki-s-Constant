/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassTargets

/-! # Budgets allowing zero weights on individual reduced classes -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass

def weightedBudget (v : ℕ → ℝ) (n P : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ f i ∧ f i ≤ 2) ∧
    ∀ a b : ℕ, n ≤ a → a ≤ b → b ≤ 2*n →
      |∑ i ∈ Ico a b, v i| ≤ 4*P + ∑ i ∈ Ico a b, f i

/-- A single nonvanishing class supplies the entire diagonal lower bound.
The threshold is uniform over real weights, including noncentered ones. -/
def weightedCostLaw (q : ℕ) [NeZero q] : Prop :=
  ∀ d : ℕ, 0 < d → ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, (P:ℝ) ≤ (log n)^A →
    ∀ w : (ZMod q)ˣ → ℝ, (∀ u, |w u| ≤ 1) → (∃ u, 1 ≤ (d:ℝ) * |w u|) →
    ∀ f, weightedBudget (w ∘ coprimePrimeUnit q) n P f →
      (n:ℝ) ≤ 1200 * (2*(q:ℝ)*d^2)^2 * (log n)^(2*A+6) * ∑ i ∈ Ico n (2*n), f i

end RokickiConstant.PrimeClass
