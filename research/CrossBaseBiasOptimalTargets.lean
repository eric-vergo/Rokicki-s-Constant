/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasDecodingTargets

/-! # Sharp absolute-error precision for decoding one bias value -/

open Filter Real

namespace RokickiConstant.CrossBase

/-- A radius isolates the first N true bits among all binary words with a given seed. -/
def biasIsolates (b S N : ℕ) (r : ℝ) : Prop :=
  ∀ d : ℕ → ℕ, (∀ j, d j ≤ 1) → (∀ j < S, d j = rokickiDigit j) →
    |streamBias b d - distinctFailureBias b| ≤ r → ∀ j < N, d j = rokickiDigit j

/-- One fixed finite seed works for every positive precision loss. The matching lower
bound uses all binary candidates and holds for every fixed finite seed. -/
def biasOptimalPrecisionLaw : Prop :=
  ∀ b : ℕ, 3 ≤ b →
    (∃ S : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      biasIsolates b S N ((1/2 : ℝ)^((1+ε)*N))) ∧
    (∀ S : ℕ, ∀ N > S, ¬ biasIsolates b S N (4 * (1/2 : ℝ)^N))

end RokickiConstant.CrossBase
