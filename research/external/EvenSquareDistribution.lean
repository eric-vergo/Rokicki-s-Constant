/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareWeak
import research.external.EvenSquareSupport
import research.external.EvenSquareNoAtoms
import research.external.EvenSquareDimension

/-! # The singular continuous distribution of the individual prime limits -/

open MeasureTheory
namespace RokickiConstant.EvenSquares

/-- The empirical law of the even exponents converges to an atomless probability
measure with full interval support and a carrier of Hausdorff dimension zero. -/
theorem distributionLaw_proof : distributionLaw :=
  ⟨biasMeasure, weakLimit_biasMeasure, biasMeasure_noAtoms, biasMeasure_support,
    ⟨carrier, carrier_measurable, (mem_ae_iff_prob_eq_one carrier_measurable).mp carrier_full,
      carrier_dimension⟩,
    typical_sample.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2⟩⟩

end RokickiConstant.EvenSquares
