/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateChangeTargets
import research.PrimeSwitchTargets

/-! # Changes in the unshifted binary expansion and after a dyadic subtraction -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch
open Template

/-- Both endpoints lie in the shell. Includes the unshifted value by setting u = 0. -/
def dyadicLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℤ, ∀ t ≤ n,
    exp (c * sqrt (log n)) ≤ (changes (rokickiConstant - u/(2:ℝ)^t) n (2*n-1) : ℝ)

def originalLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    exp (c * sqrt (log n)) ≤ (changes rokickiConstant 0 (n-1) : ℝ)

end RokickiConstant.MarkedMoments.Lag.Switch
