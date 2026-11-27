/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.SpectrumTransferNecessity
import research.SpectrumTransferSufficiency
import research.SpectrumTransferQuarter

/-!
# The exact error spectrum of congruence rules

The limiting errors of the deterministic congruence rules for predicting whether the least
quadratic nonresidue of an eligible prime is `3` modulo `4` are exactly the admissible values
`a + bρ` with rational `a, b`, `|b| ≤ 1` and `0 < a + bρ < 1`.
-/

namespace RokickiConstant.PNT.ModulusTargets

/-- **The error spectrum.** A real number is the limiting error of a deterministic rule on the
residue of the prime modulo some positive integer exactly when it is admissible. -/
theorem errorSpectrum_proof : errorSpectrum := fun v ↦
  ⟨errorNecessity_proof v, errorSufficiency_proof v⟩

end RokickiConstant.PNT.ModulusTargets

#print axioms RokickiConstant.PNT.ModulusTargets.errorSpectrum_proof
#print axioms RokickiConstant.PNT.ModulusTargets.quarterExample_proof
