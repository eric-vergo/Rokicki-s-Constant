/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorDivergenceTargets
import research.PrimeXorParityTargets

/-! # Filters without positive orders divisible by four -/

open Filter Topology
namespace RokickiConstant.PrimeXor
open GapWords

/-- Compare on the same signs, preserving all terms of order zero exactly. -/
def noFourComparison : Prop :=
  ∀ w : ℝ → ℝ, admissible w → ∀ S : Set ℕ, (∀ q : ℕ, 0 < q → 4*q ∉ S) →
    ∃ x : ℕ → Bit, Normal x ∧ blockNormal 4 x ∧
      Tendsto (fun N ↦ physicalScore w S x N - physicalScore w S (parityCode 4 x) N)
        atTop (𝓝 0)

end RokickiConstant.PrimeXor
