/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapMeanScale
import research.GapCarryPackets

/-! # Two matching past packets and a pair of conflicting future intervals -/

namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- Unmultiplied packet signature at start n. The terminal gap tail starts at n+L. -/
noncomputable def signature (n L : ℕ) := blockNumerator n L % 2^L

/-- Strict lower numerator and inclusive upper numerator in units of 2^(-J).
The quadratic envelope uses the terminal index, without the larger prime value. -/
noncomputable def futureUpper (t J : ℕ) := blockNumerator t J + remainderBound (t+J)

/-- Both inequalities can include equality because the lower envelope is open. -/
def pairWitness (B n m L J : ℕ) : Prop :=
  signature n L = signature m L ∧
  futureUpper (n+L) J ≤ blockNumerator (m+L) J ∧
  B * (futureUpper (m+L) J - blockNumerator (n+L) J) ≤ 2^(L+J)

/-- The tails at equal signatures differ by an integer multiple of D/b. -/
def pairLatticeLaw : Prop :=
  ∀ q : ℚ, (q : ℝ) = primeSeries → ∀ n m L : ℕ, signature n L = signature m L →
    ∃ z : ℤ, (q.den : ℝ) * (gapTail (m+L) - gapTail (n+L)) = 2^L * z

/-- A single finite pair excludes every denominator through B. -/
def pairExclusionLaw : Prop :=
  ∀ q : ℚ, (q : ℝ) = primeSeries → ∀ B n m L J : ℕ, pairWitness B n m L J → B < q.den

end RokickiConstant.GapCarry
