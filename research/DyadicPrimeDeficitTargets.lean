/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FixedGridLossTargets
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Data.Nat.Factorization.Induction

/-! # The dyadic prime count deficit and continued-fraction denominators -/

open Filter Topology Real
namespace RokickiConstant.Stammer

/-- The second-order difference in the actual prime count at x and 2x. -/
def dyadicPrimeDeficitLaw : Prop :=
  Tendsto (fun x : ℕ ↦ (2*(x.primeCounting:ℝ) - (2*x).primeCounting)*log x^2/x)
    atTop (𝓝 (2*log 2))

/-- Odd parts of the reduced denominators of the ordinary convergents escape every bound. -/
def convergentOddPartEscape : Prop :=
  Tendsto (fun n ↦ ordCompl[2] (rokickiConstant.convergent n).den) atTop atTop

end RokickiConstant.Stammer
