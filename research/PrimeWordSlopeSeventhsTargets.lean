/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlopePeakTargets

/-! # Does the numerator change the minimum at denominator seven? -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

/-- At equality for slope 2/7 the period comparison would require
a 24-letter overlap with these two centered totals. -/
def seventhsPeriodLaw : Prop :=
  ∀ (P Q : ℕ) (f g : ℕ → Fin 2), 0 < P → 0 < Q → P+Q = 28 →
    Function.Periodic f P → Function.Periodic g Q →
    (∀ i < 24, f i = g i) →
    (∑ i ∈ range P, slopeWeight 2 7 f i) = 1 →
    (∑ i ∈ range Q, slopeWeight 2 7 g i) = -1 → False

/-- Here t counts words in excess of 25, so the proposed minima are
28 and 29 respectively. Both slopes are in lowest terms. -/
def seventhsMinimumLaw : Prop :=
  (∀ t : ℕ, slopeFeasible 1 7 25 t ↔ 3 ≤ t) ∧
    ∀ t : ℕ, slopeFeasible 2 7 25 t ↔ 4 ≤ t

end RokickiConstant.MarkedMoments.Lag.Words.Loops
