/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimePairBandTargets

/-! # Uniform triple bounds and the second moment of the forward prime count -/

open Finset Filter Real
namespace RokickiConstant.PrimeTupleSelberg
open PNT GapCarry

/-- A divisor majorant with a bounded second moment. -/
noncomputable def tripleLoss (h : ℕ) : ℝ :=
  ∑ d ∈ h.divisors, 1 / (d : ℝ) ^ (3 / 4 : ℝ)

/-- The three positive differences of a triple enter separately. -/
def uniformTripleLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h k : ℕ, 0 < h → h < k →
    (primeCount (fun p ↦ (p+h).Prime ∧ (p+k).Prime) X : ℝ) * log X ^ 3 ≤
      C * X * (tripleLoss h * tripleLoss k * tripleLoss (k-h))

/-- Averaging over the whole triangle costs no additional logarithm. -/
def tripleLossLaw : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ H : ℕ,
    ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc h H, tripleLoss h * tripleLoss k * tripleLoss (k-h) ≤
      A * H^2

/-- Uniform in every depth up to the shell width and every interval up to log N. -/
def countMomentLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, L ≤ N → ∀ a : ℝ, a ≤ log N →
    ∑ i ∈ Ico N (2*N), (futureCount (i+L) a : ℝ)^2 ≤ C*N

/-- The weighted count vanishes in mean whenever the total weight is sublinear. -/
def countMassLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ b L k : ℕ, L ≤ N →
    weightedCount b N L k (log N) ^ 2 ≤ C*N * weightMass b N L k (log N)

end RokickiConstant.PrimeTupleSelberg
