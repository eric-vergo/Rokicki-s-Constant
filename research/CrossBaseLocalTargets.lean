/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRace
import research.CrossBaseFifteenthsWord

/-! # A local periodicity criterion at every rational intercept -/

namespace RokickiConstant.CrossBase.Sync

/-- Signed first digit of the difference from a sparse periodic reading,
computed from the five bits beginning at 2i. -/
def defect (d : ℕ → ℕ) (i : ℕ) : ℤ :=
  state d (i + 1) - 4 * state d i + 3 * (2 * (d (2 * i) : ℤ) + d (2 * i + 1))

/-- A candidate phase digit from the original bit and the doubled window. -/
def correction (d : ℕ → ℕ) (s : ℤ) (i : ℕ) : ℤ := d i - s * defect d i

/-- A periodic binary word agrees with the correction from some point on. -/
def binaryPeriod (d : ℕ → ℕ) (s : ℤ) : Prop :=
  ∃ (w : ℕ → ℕ) (N L : ℕ), 0 < L ∧ (∀ i, w i ≤ 1) ∧ Function.Periodic w L ∧
    ∀ i ≥ N, correction d s i = w i

/-- The unrestricted rational-intercept test for either sign. -/
def localLaw : Prop :=
  ∀ (d : ℕ → ℕ) (s : ℤ), (∀ i, d i ≤ 1) → (s = 1 ∨ s = -1) →
    (∀ K, ∃ n, ∀ j < K, d (n + j) = 0) → (∀ K, ∃ n, ∀ j < K, d (n + j) = 1) →
    ((∃ r : ℚ, 3 * binaryTail d 0 - s * expansionTail 4 d 0 = r) ↔ binaryPeriod d s)

/-- A seven-bit obstruction independent of the odd denominator. -/
def wordRestriction : Prop :=
  ∀ (d : ℕ → ℕ) (s A : ℤ) (t Q : ℕ), (∀ i, d i ≤ 1) → (s = 1 ∨ s = -1) → Odd Q →
    (∀ K, ∃ n, ∀ j < K, d (n + j) = 0) → (∀ K, ∃ n, ∀ j < K, d (n + j) = 1) →
    3 * binaryTail d 0 - s * expansionTail 4 d 0 = A / (2 ^ t * Q) →
    ∀ j, has0010010 d j → j < t

end RokickiConstant.CrossBase.Sync
