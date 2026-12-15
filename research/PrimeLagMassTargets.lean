/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagLoss
import research.PrimeLagUnit

/-! # Positive sums for the absolute main-term bounds after cancellation -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg

/-- Visible divisors after summing a nonzero displacement over a short interval. -/
noncomputable def visible (H n : ℕ) :=
  ∑ d ∈ n.divisors, if d ≤ H then (d:ℝ) else 0

/-- Removing one power of the divisor leaves a single harmonic loss. -/
def visibleMassLaw : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H X : ℕ,
    ∑ n ∈ Ioc 0 X, tripleLoss n ^ k * visible H n / (n:ℝ)^2 ≤ C * (1 + log H)

/-- Any fixed gcd power, including the square at a shared prime on the diagonal. -/
def gcdMassLaw : Prop :=
  ∀ k j : ℕ, 0 < j → ∃ C : ℝ, 0 < C ∧ ∀ X a : ℕ, 0 < a →
    ∑ n ∈ Ioc 0 X, tripleLoss n ^ k * (n.gcd a : ℝ)^j / (n:ℝ)^(j+1) ≤
      C * tripleLoss a ^ (k+1)

/-- The exact Ramanujan majorant on squarefree moduli. -/
def atomBoundLaw : Prop :=
  ∀ q : ℕ, Squarefree q → (q:ℝ) / q.totient ≤ tripleLoss q ^ 2 ∧
    ∀ a : ℕ, |atom q a| ≤ (q.gcd a:ℝ) / q.totient

end RokickiConstant.MarkedMoments.Lag
