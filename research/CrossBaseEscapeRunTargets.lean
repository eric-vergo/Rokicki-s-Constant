/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEscapeTargets

/-! # Alternating matches and constant runs among the three rotations -/

namespace RokickiConstant.CrossBase.Escape

/-- A match to the alternating phase has zero signed difference and a constant
borrow. Three rotations in the next period include both alternating orientations
and a constant run. All three segments have twice the input length. -/
def escapeRunTransport : Prop :=
  ∀ (P : ℕ) (δ B K L u : ℕ → ℤ), Input P δ B → Division δ B K L u →
    ∀ (n m : ℕ) (b : ℤ), (b = 0 ∨ b = 1) →
    (∀ i < m, δ (n + i) = 0) → (∀ i ≤ m, B (n + i) = b) →
    ∀ x y : ℤ, (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 ∨ x = b ∧ y = b) →
    ∃ j < 3, ∀ i < m, u (2 * (n + j * P + i)) = x ∧ u (2 * (n + j * P + i) + 1) = y

end RokickiConstant.CrossBase.Escape
