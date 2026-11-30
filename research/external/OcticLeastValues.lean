/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.DyadicLeastValues
import research.external.OcticPositiveSplitting
import research.external.CrossBaseBias

/-! # The actual least eighth-power nonresidue and least nonsquare -/

namespace RokickiConstant.DyadicNonresidue

/-- Natural relative densities on primes congruent to one modulo eight
for which two is an eighth power. -/
theorem octic_leastValueBiasLaw : leastValueBiasLaw 3 :=
  leastValueBiasLaw_of_positive (by decide) octicSplitting

/-- The octic conditional limit is irrational and strictly below the quartic
conditional limit. Each density uses its own eligible primes. -/
theorem octic_bias_comparison :
    Irrational (CrossBase.distinctFailureBias 8) ∧
    CrossBase.distinctFailureBias 8 < CrossBase.distinctFailureBias 4 ∧
    CrossBase.distinctFailureBias 4 < 1/2 :=
  ⟨(External.distinctFailureBiasLaw.1 3 (by decide)).1,
    (External.distinctFailureBiasLaw.1 2 (by decide)).2⟩

end RokickiConstant.DyadicNonresidue
