/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairLongTargets
import research.GapThinTargets

/-! # A tuple bound at growing dimension with restricted difference product -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg
open PNT

/-- Discarding prime factors of the difference product costs at most half
of the mass remaining after sieving through B. -/
def differenceMassLaw : Prop :=
  ∀ B D Y : ℕ, 0 < B → 0 < D → 2*D.primeFactors.card ≤ B →
    log ((Y:ℝ)+1) ≤ 2*B*reciprocalMass (harmonicSupport (B.factorial*D) Y)

/-- The cutoff X applies to the prime anchor only. No singular product occurs
on the right, since the loss is absorbed in the choice of B. -/
def shortTupleLaw : Prop :=
  ∀ X r B : ℕ, 1 < X → 0 < r → r*log (log X) ≤ log X/2 → 2*r^2 ≤ B →
    ∀ T : Finset ℕ, T.card = r → 2*(∏ d ∈ differences T, d).primeFactors.card ≤ B →
      (primeCount (fun n ↦ ∀ t ∈ T, (n+t).Prime) X:ℝ)*log X^r ≤
        (320*r*(B:ℝ))^r*X

end RokickiConstant.PrimeTupleSelberg
