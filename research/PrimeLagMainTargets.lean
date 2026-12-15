/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagMassTargets
import Mathlib.Data.Nat.Dist

/-! # Diagonal and off-diagonal bounds after averaging a prime anchor -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg

/-- The modulus range of the Ramanujan test after dropping the zero coefficients. -/
def squarefreeRange (R : ℕ) := (Ioc 0 R).filter Squarefree

/-- Two positive offsets on one side of an odd prime. -/
noncomputable def mainPair (R a b : ℕ) : ℝ :=
  ∑ r ∈ squarefreeRange R, ∑ s ∈ squarefreeRange R, unitProduct a b (Nat.dist a b) r s

/-- At most a bounded edge contribution after deleting the diagonal. -/
def progressionTurnLaw : Prop :=
  ∀ a H j k : ℕ, Squarefree j → Squarefree k →
    |∑ b ∈ (Ioc 0 H).erase a, if j ∣ b ∧ k ∣ Nat.dist a b then turnRe b else 0| ≤ 5

/-- Summing over b gains cancellation only when b differs from a. -/
def mainPairLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R H a : ℕ, 0 < a → a ≤ H →
    |mainPair R a a| ≤ C * (1 + log R) * tripleLoss a ^ 17 ∧
    |∑ b ∈ (Ioc 0 H).erase a, turnRe b * mainPair R a b| ≤
      C * (1 + log H)^2 * tripleLoss a ^ 17

/-- The main term of a one-sided imaginary divisor window. -/
def mainWindowLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R H : ℕ,
    ∑ a ∈ Ioc 0 H, ∑ b ∈ Ioc 0 H, turnRe a * turnRe b * mainPair R a b ≤
      C * H * (1 + log R + (1 + log H)^2)

end RokickiConstant.MarkedMoments.Lag
