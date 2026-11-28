/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasOptimalTargets

/-! # Precision in terms of the first unused prime digit -/

open Filter Real Topology

namespace RokickiConstant.CrossBase

/-- Exclusive end of the constant run containing the first unused digit of a length-N prefix.
Index zero is the prime three. -/
noncomputable def primeRunEnd (N : ℕ) : ℕ :=
  sInf {j : ℕ | N ≤ j ∧ rokickiDigit j ≠ rokickiDigit N}

/-- One finite seed puts the least absolute precision within three bits of the
exclusive end of the run containing the first unused digit, eventually at every depth. -/
def biasRunEndLaw : Prop := ∀ b : ℕ, 3 ≤ b → ∃ S : ℕ,
  (∀ᶠ N : ℕ in atTop, biasIsolates b S N ((1/2 : ℝ)^(biasBitCost b S N)) ∧
    primeRunEnd N ≤ biasBitCost b S N + 3 ∧ biasBitCost b S N ≤ primeRunEnd N + 2) ∧
  (∃ᶠ N : ℕ in atTop, biasBitCost b S N ≤ N + 3)

/-- Joint statement at a single seed: the ratio tends to one, both run-end bounds
hold eventually, and the excess is at most three and arbitrarily large on subsequences. -/
def biasRunEndAndExcessLaw : Prop := ∀ b : ℕ, 3 ≤ b → ∃ S : ℕ,
  Tendsto (fun N : ℕ ↦ (biasBitCost b S N : ℝ)/N) atTop (𝓝 1) ∧
  (∀ᶠ N : ℕ in atTop, primeRunEnd N ≤ biasBitCost b S N + 3 ∧
    biasBitCost b S N ≤ primeRunEnd N + 2) ∧
  (∃ᶠ N : ℕ in atTop, biasBitCost b S N ≤ N + 3) ∧
  ∀ C : ℕ, ∃ᶠ N : ℕ in atTop, N+C < biasBitCost b S N

end RokickiConstant.CrossBase
