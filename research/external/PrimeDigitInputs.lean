/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.Shiu
import RokickiConstantPNT.DigitDensity

/-! # Joint density and run inputs for the original prime digits -/

open Filter Topology Finset

namespace RokickiConstant.External

/-- The original digit sequence has density one half and zero runs of every length. -/
theorem rokickiDigit_mean_and_zero_runs :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n)
      atTop (𝓝 (1 / 2)) ∧
    (∀ L : ℕ, ∃ n : ℕ, ∀ i < L, Real.rokickiDigit (n + i) = 0) := by
  refine ⟨PNT.tendsto_rokickiDigit_mean, ?_⟩
  exact (consecutivePrimesRuns_four (Or.inl rfl)).exists_forall_lt_rokickiDigit_eq
    fun _ ↦ Real.rokickiDigit_eq_zero_iff

end RokickiConstant.External

#print axioms RokickiConstant.External.rokickiDigit_mean_and_zero_runs
