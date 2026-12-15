/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordShellTargets

/-! # Opposite signed returns to a common length-k word -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

/-- Each interval includes both copies of the common word. The sign sum runs
from the first start inclusive to the second start exclusive. -/
def loopLaw : Prop :=
  ∀ k t : ℕ, 0 < k → ∀ S : Finset (Fin k → Fin 2), S.card ≤ k+t →
    ∀ x y u v : ℕ, x < y → u < v →
      primeBlock k x = primeBlock k y → primeBlock k x = primeBlock k u →
      primeBlock k u = primeBlock k v →
      (∀ i ∈ Icc x y, primeBlock k i ∈ S) →
      (∀ i ∈ Icc u v, primeBlock k i ∈ S) →
      Switch.lead x < Switch.lead y → Switch.lead v < Switch.lead u →
      k ≤ 2*t^2+t

/-- The quadratic bound on the actual prime intervals. -/
def sharpLoopLaw : Prop :=
  ∀ k t : ℕ, 0 < k → ∀ S : Finset (Fin k → Fin 2), S.card ≤ k+t →
    ∀ x y u v : ℕ, x < y → u < v →
      primeBlock k x = primeBlock k y → primeBlock k x = primeBlock k u →
      primeBlock k u = primeBlock k v →
      (∀ i ∈ Icc x y, primeBlock k i ∈ S) →
      (∀ i ∈ Icc u v, primeBlock k i ∈ S) →
      Switch.lead x < Switch.lead y → Switch.lead v < Switch.lead u →
      2*k ≤ t^2+1

end RokickiConstant.MarkedMoments.Lag.Words
