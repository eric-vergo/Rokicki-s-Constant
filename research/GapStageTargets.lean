/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapSparseModelTargets

/-! # Prime input for sparse stages and packing of bounded chains -/

open Filter Finset
namespace RokickiConstant.GapModel

noncomputable def shortCount (B n : ℕ) := ((range n).filter fun i ↦ step primes i ≤ B).card

/-- The threshold and desired reciprocal density are fixed before taking the cutoff. -/
def stageInputLaw : Prop :=
  ∀ B A : ℕ, ∀ᶠ n in atTop, A * shortCount B n ≤ n

/-- Every sufficiently late chain with gaps at most B has bounded length uniformly in
its starting index. The bound can be enormous even for a fixed B. -/
def boundedChainLaw : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ᶠ n in atTop, ∃ i ∈ Ico n (n+K), B < step primes i

end RokickiConstant.GapModel
