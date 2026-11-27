/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapWheelTargets
import Mathlib.NumberTheory.Primorial

/-! # Error targets for the wheel through the primes below its starting prime -/

open Filter Topology Real
open RokickiConstant.ErdosTailOrbit

namespace RokickiConstant.GapWheelTargets

/-- Number of complete shared prime gaps before the wheel visits the starting prime squared. -/
noncomputable def sharedGaps (n : ℕ) := Nat.count Nat.Prime (Nat.nth Nat.Prime n ^ 2) - n - 1

/-- The difference between the true prime gap tail and the primorial wheel lower bound. -/
noncomputable def primorialSurplus (n : ℕ) : ℝ :=
  let p := Nat.nth Nat.Prime n
  gapTail n - wheelValue (primorial (p - 1)) p

/-- The first skipped square gives a lower bound. The post-prefix tail determines the upper bound. -/
def primorialBounds : Prop := ∀ n : ℕ,
  1 / (2 : ℝ) ^ (sharedGaps n + 1) ≤ primorialSurplus n ∧
    primorialSurplus n < gapTail (n + sharedGaps n) / 2 ^ sharedGaps n

/-- The negative binary logarithm of the surplus is asymptotic to p²/(2 log p). -/
def primorialRate : Prop :=
  Tendsto (fun n : ℕ ↦ let p : ℝ := Nat.nth Nat.Prime n
    (-log (primorialSurplus n) / log 2) * (2 * log p) / p ^ 2) atTop (𝓝 1)

end RokickiConstant.GapWheelTargets
