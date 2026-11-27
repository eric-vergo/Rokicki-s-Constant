/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SpectrumTransferTargets

/-! # Eventual realization of an error on the canonical moduli -/

open Filter
open scoped Topology

namespace RokickiConstant.PNT.ModulusTargets

/-- At level `N` a deterministic rule reading the canonical modulus realizes the error `v`. -/
def canonicalAttained (N : ℕ) (v : ℝ) : Prop :=
  ∃ G : ℕ → Prop, Tendsto (disagreement (predictionModulus N) G) atTop (𝓝 v)

/-- Every admissible limiting error occurs at every sufficiently large canonical level. -/
def eventualCanonicalAttainment : Prop :=
  ∀ v : ℝ, admissibleError v → ∀ᶠ N : ℕ in atTop, canonicalAttained N v

end RokickiConstant.PNT.ModulusTargets
