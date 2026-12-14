/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCarrier

/-! # Normality transfer independently of atomlessness -/

open Filter Topology MeasureTheory Finset
namespace RokickiConstant.EvenSquares

/-- All sparse prime subsequences retain the digit mean and have strictly interior
binary tails. Their values inherit exactly the binary normality status of ρ. -/
def normalityLaw : Prop :=
  (∀ s : ℕ → ℕ, SparseDeletion.Sparse s →
    Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, (Real.rokickiDigit (s i) : ℝ)) / N)
      atTop (𝓝 (1 / 2)) ∧
    ∀ n, binaryTail (Real.rokickiDigit ∘ s) n ∈ Set.Ioo (0 : ℝ) 1) ∧
  (∀ x, SparseDeletion.primeSample x → (x.IsNormal 2 ↔ Real.rokickiConstant.IsNormal 2)) ∧
  (∀ᵐ x ∂biasMeasure, x.IsNormal 2 ↔ Real.rokickiConstant.IsNormal 2)

end RokickiConstant.EvenSquares
