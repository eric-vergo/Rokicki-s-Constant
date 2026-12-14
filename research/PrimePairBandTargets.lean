/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleUpperBound
import research.GapIntensityTargets

/-! # Uniform prime-pair sieve with an averaged divisor loss -/

open Finset Filter Real
namespace RokickiConstant.PrimeTupleSelberg
open PNT

/-- The singular factor is bounded by a weight with bounded mean on proportional bands. -/
noncomputable def pairLoss (h : ℕ) : ℝ := ∑ d ∈ h.divisors, 1 / √(d:ℝ)

/-- A single constant and height threshold, including all positive shifts. -/
def uniformPairLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h →
    (primeCount (fun p ↦ (p+h).Prime) X : ℝ) * log X ^ 2 ≤ C * X * pairLoss h

/-- Any interval of positive shifts pays a main term proportional to its size
and at most a square-root endpoint loss. -/
def pairLossLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a b : ℕ, a ≤ b →
    ∑ h ∈ Ioc a b, pairLoss h ≤ C * ((b-a:ℕ) + √(b:ℝ))

/-- At most half the genuine consecutive gaps lie in a sufficiently narrow
fixed relative band around the mean. -/
def narrowBandLaw : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
    2 * ((Ico N (2*N)).filter fun i ↦
      |(GapCarry.blockNumerator i 1 : ℝ) / log N - 1| < δ).card ≤ N

end RokickiConstant.PrimeTupleSelberg
