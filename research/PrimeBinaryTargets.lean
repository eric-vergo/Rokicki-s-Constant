/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat

/-! # Two analytic hypotheses for many frequent binary words -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Binary

variable (z : ℕ → Fin 2)

/-- Zero has positive sign. -/
noncomputable def sign (i : ℕ) : ℝ := if z i = 1 then -1 else 1

noncomputable def lead (n : ℕ) : ℝ := ∑ i ∈ range n, sign z i

def leadLaw : Prop :=
  ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ i ≤ 3*n, |lead z i| ≤ K*n*exp (-c * sqrt (log n))

/-- Local costs for discrepancy from zero on every subinterval of the shell. -/
def budget (n P : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ f i ∧ f i ≤ 2) ∧
    ∀ a b : ℕ, n ≤ a → a ≤ b → b ≤ 2*n →
      |∑ i ∈ Ico a b, sign z i| ≤ 4*P + ∑ i ∈ Ico a b, f i

def budgetLaw : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ b B : ℝ, 0 < b ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, 0 < P → (P:ℝ) ≤ (log n)^A →
      ∀ f, budget z n P f → b*n ≤ (log (n:ℝ))^B * ∑ i ∈ Ico n (2*n), f i

end RokickiConstant.MarkedMoments.Lag.Binary
