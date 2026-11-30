/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.DyadicLeastValues
import research.external.DyadicPositiveSplitting
import research.external.QuarticLeastValues

/-! # The genuine least-nonresidue law for every dyadic radix at least four -/

namespace RokickiConstant.DyadicNonresidue

/-- For every fixed radix at least four, the eligible class-three density, the
strict-failure density, and their conditional quotient use the actual least
positive nonresidues at prime moduli. -/
theorem dyadic_leastValueBiasLaw (k : ℕ) (hk : 2 ≤ k) : leastValueBiasLaw k := by
  rcases hk.eq_or_lt with rfl | h
  · refine ⟨QuarticNonresidue.leastValues_class_three, ?_, ?_⟩
    · convert QuarticNonresidue.leastValues_distinct using 1
      norm_num
      rfl
    · have h4 : CrossBase.distinctFailureBias 4 =
          3 * (Real.rokickiConstant - 2 * Real.rokickiConstantBase 4) := by
        norm_num [CrossBase.distinctFailureBias]
      rw [show 2^2 = 4 by decide, h4]
      exact QuarticNonresidue.leastValues_strict_class_three
  · exact leastValueBiasLaw_of_positive hk (dyadicSplitting k h)

end RokickiConstant.DyadicNonresidue
