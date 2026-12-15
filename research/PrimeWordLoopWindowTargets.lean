/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopTargets

/-! # Window bound for periods of opposite sign -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

/-- A common prefix all but `s` places long in the sum of the two periods
forces a bound on both periods together. -/
def windowLaw : Prop :=
  ∀ (f g : ℕ → ℤ) (P Q s : ℕ), Function.Periodic f P → Function.Periodic g Q →
    0 < ∑ i ∈ range P, f i → (∑ i ∈ range Q, g i) < 0 →
    (∀ i, f i ≤ 1) → (∀ i, -1 ≤ g i) →
    (∀ i, i + s < P + Q → f i = g i) → P + Q ≤ 2*s^2

end RokickiConstant.MarkedMoments.Lag.Words.Loops

