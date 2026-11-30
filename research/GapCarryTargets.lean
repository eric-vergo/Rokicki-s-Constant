/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErdosTailOrbit

/-! # Terminal gap bounds after congruence blocks -/

namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- Integer obtained by Horner's rule from L genuine consecutive gaps. -/
noncomputable def blockNumerator (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | L+1 => 2 * blockNumerator n L + (Nat.nth Nat.Prime (n+L+1) - Nat.nth Nat.Prime (n+L))

/-- A rational full series imposes a lower bound after every modular block. -/
def terminalResidueBound : Prop :=
  ∀ (q : ℚ), (q : ℝ) = primeSeries → ∀ n L : ℕ,
    (2 : ℝ)^L ≤ q.den * (gapTail (n+L) + (blockNumerator n L % 2^L : ℕ))

/-- Positive gaps in geometrically increasing dyadic congruence classes can
force irrationality if their terminal gap tails are small on the same scale. -/
def congruenceExitCriterion : Prop :=
  (∀ B : ℕ, ∃ n L : ℕ,
    (∀ j < L, 2^(j+1) ∣ Nat.nth Nat.Prime (n+j+1)-Nat.nth Nat.Prime (n+j)) ∧
    B * gapTail (n+L) < (2 : ℝ)^L) → Irrational primeSeries

end RokickiConstant.GapCarry
