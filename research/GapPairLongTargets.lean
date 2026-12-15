/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairRateTargets
import research.PrimeTupleHarmonic

/-! # Open estimates at and beyond the necessary length for the pair test -/

open Filter Real
namespace RokickiConstant

namespace PrimeTupleSelberg

/-- Keep primes up to B out of each factor at cost at most B in harmonic mass. -/
def factorialMassLaw : Prop :=
  ∀ B Y : ℕ, 0 < B →
    log ((Y:ℝ)+1) ≤ B * reciprocalMass (harmonicSupport B.factorial Y)

end PrimeTupleSelberg

namespace GapCarry

/-- An order range containing fixed multiples of log log N. The cost here
still exceeds the additive precision required by the pair test. -/
def pairLongLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ log (log N)^2 →
    k * (log (log N) - C*log (log (log N))) ≤ pairEntropy N k

end GapCarry
end RokickiConstant
