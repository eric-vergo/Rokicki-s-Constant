/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSyncTargets

/-! # The left context of a constant or alternating run -/

namespace RokickiConstant.CrossBase

/-- Under a fifteenths relation any two long late period-two runs with
the same initial pair have identical preceding blocks. -/
def runContext : Prop :=
  ∀ (d : ℕ → ℕ) (s A : ℤ) (t : ℕ), (∀ i, d i ≤ 1) → (s = 1 ∨ s = -1) →
    3 * binaryTail d 0 = A / (2 ^ t * 15) + s * expansionTail 4 d 0 →
    ((15 : ℤ) ∣ A + s * 2 ^ t ∨ (15 : ℤ) ∣ A + s * 2 ^ t * 4) →
    ∀ (k n m l : ℕ), runTwo d n l → runTwo d m l → d n = d m → d (n + 1) = d (m + 1) →
      6 * 2 ^ k ≤ l + 3 → (t + 2) * 2 ^ (k + 1) ≤ min n m →
      ∀ j ≤ 2 ^ k, d (n - j) = d (m - j)

end RokickiConstant.CrossBase
