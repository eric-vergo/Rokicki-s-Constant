/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasTargets

/-! # Precision required to recover the prime digits from one bias value -/

open Real

namespace RokickiConstant.CrossBase

/-- The same bias expression for an arbitrary candidate binary stream. -/
noncomputable def streamBias (b : ℕ) (d : ℕ → ℕ) : ℝ :=
  2 * (b - 1 : ℝ) / (b - 2 : ℝ) *
    (binaryTail d 0 - (b : ℝ) / 2 * expansionTail b d 0)

/-- At any sufficiently small relative precision loss, a fixed seed and an interval
of the stated width distinguish the first N original bits from every competing stream. -/
def biasPrecisionLaw : Prop :=
  ∀ b : ℕ, 4 ≤ b → ∀ ε : ℝ, 0 < ε → ∃ S : ℕ, ∀ N ≥ S, ∀ d : ℕ → ℕ,
    (∀ j, d j ≤ 1) → (∀ j < S, d j = rokickiDigit j) →
    |streamBias b d - distinctFailureBias b| ≤ (1 / 2 : ℝ) ^ ((1 + ε) * N) →
    ∀ j < N, d j = rokickiDigit j

/-- Exact equality of the two real values determines the entire stream after a finite seed. -/
def biasSeedUniqueness : Prop :=
  ∀ b : ℕ, 4 ≤ b → ∃ S : ℕ, ∀ d : ℕ → ℕ, (∀ j, d j ≤ 1) →
    (∀ j < S, d j = rokickiDigit j) → streamBias b d = distinctFailureBias b → d = rokickiDigit

end RokickiConstant.CrossBase
