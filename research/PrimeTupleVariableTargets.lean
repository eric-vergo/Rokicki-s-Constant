/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapThinTargets

/-! # A growing-dimensional sieve for prime offsets -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg
open PNT

/-- No diameter restriction and no shell threshold depending on the shape. -/
def variableDimensionLaw : Prop :=
  ∀ X r : ℕ, 1 < X → 0 < r → r*log (log X) ≤ log X/2 →
    ∀ T : Finset ℕ, T.card = r →
      (primeCount (fun n ↦ ∀ t ∈ T, (n+t).Prime) X:ℝ) * log X^r ≤
        exp (128*(r:ℝ)^6)*X * ∏ d ∈ differences T, tripleLoss d

end RokickiConstant.PrimeTupleSelberg
