/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSyncTargets

/-! # Recovering constant triples from the prime-race residue -/

namespace RokickiConstant.CrossBase

/-- Signed excess of ones in the first n digits. -/
def lead (d : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, (2 * (d j : ℤ) - 1)

/-- A single residue on each parity class detects all constant triples
at doubled indices. The two detecting residues differ. -/
def raceRestriction (d : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ r u : ℤ, r % 3 ≠ u % 3 ∧ ∀ i, t ≤ 2 * i →
    (d (2 * i) = d (2 * i + 1) ∧ d (2 * i + 1) = d (2 * i + 2) ↔
      lead d i % 3 = (if i % 2 = 0 then r else u) % 3)

/-- Both signed fifteen-grid relations force the residue rule. -/
def fifteenthsRace : Prop :=
  ∀ (d : ℕ → ℕ) (s A : ℤ) (t : ℕ), (∀ i, d i ≤ 1) → (s = 1 ∨ s = -1) →
    3 * binaryTail d 0 = A / (2 ^ t * 15) + s * expansionTail 4 d 0 →
    ((15 : ℤ) ∣ A + s * 2 ^ t ∨ (15 : ℤ) ∣ A + s * 2 ^ t * 4) →
    raceRestriction d t

end RokickiConstant.CrossBase
