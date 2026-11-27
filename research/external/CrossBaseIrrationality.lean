/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseIrrationality
import research.external.Shiu
import RokickiConstant.General.GeneratingSeries

/-! # Irrational sums and differences for the original prime digits -/

namespace RokickiConstant.External

/-- The sum and difference of the original binary and base-four values are irrational. -/
theorem crossBase_binaryBaseFourIrrationality : CrossBase.binaryBaseFourIrrationality :=
  CrossBase.binaryBaseFourIrrationality_of_runs (consecutivePrimesRuns_four (.inl rfl))
    (consecutivePrimesRuns_four (.inr rfl))

/-- In generating-series notation both real values `ρ ± F(1/4)` are irrational. -/
theorem irrational_sum_and_difference_digitSeries_fourth :
    Irrational (Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re) ∧
      Irrational (Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re) := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re]
  exact crossBase_binaryBaseFourIrrationality

#print axioms crossBase_binaryBaseFourIrrationality
#print axioms irrational_sum_and_difference_digitSeries_fourth

end RokickiConstant.External
