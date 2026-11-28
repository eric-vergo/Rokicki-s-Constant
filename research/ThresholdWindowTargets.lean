/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.Chebyshev

/-! # The local prime-number estimate sufficient for proportional threshold displacement -/

open Filter Real
open scoped Topology
namespace RokickiConstant.ErdosResidueTargets

/-- Strict prime count at the dyadic threshold. -/
def dyadicCount (k : ℕ) : ℕ := Nat.count Nat.Prime (2^k)

/-- The lower endpoint of a backward interval of a fixed multiple of the prime count. -/
noncomputable def windowStart (a : ℝ) (k : ℕ) : ℕ := 2^k - ⌊a*dyadicCount k⌋₊

/-- The counts in each fixed-width family of short intervals on the indicated scale. -/
def primeWindowLaw : Prop := ∀ a : ℝ, 0<a →
  Tendsto (fun k : ℕ ↦ ((dyadicCount k : ℝ) - Nat.count Nat.Prime (windowStart a k)) *
    (k * log 2)^2 / 2^k) atTop (𝓝 a)

/-- Chebyshev's theta error at all natural endpoints is little-o of n/log n. -/
def thetaLogSaving : Prop :=
  Tendsto (fun n : ℕ ↦ (Chebyshev.theta n - n) * log n / n) atTop (𝓝 0)

end RokickiConstant.ErdosResidueTargets
