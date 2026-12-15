/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeTargets

/-! # The order-four obstruction to nonalternating intercepts -/

namespace RokickiConstant.CrossBase

/-- If the period after dyadic clearance divides four times an odd number,
either sign forces the denominator back to the fifteenths grid. -/
def oddQuarterPeriodRestriction : Prop :=
  ∀ (d : ℕ → ℕ) (L t : ℕ) (r : ℚ), Odd L → (∀ j, d j ≤ 1) →
    (∀ N, ∃ n, ∀ j < N, d (n + j) = 0) → (∀ N, ∃ n, ∀ j < N, d (n + j) = 1) →
    (∃ A : ℤ, (2 : ℝ) ^ t * (4 ^ (4 * L) - 1) * r = A) →
    (3 * binaryTail d 0 + expansionTail 4 d 0 = r ∨
      3 * binaryTail d 0 - expansionTail 4 d 0 = r) →
    ∃ B : ℤ, (2 : ℝ) ^ t * 15 * r = B

/-- A periodic pair whose binary readings differ by a third modulo one cannot
satisfy the fixed-point relation for their signed sparse difference. -/
def thirdCollisionImpossible : Prop :=
  ∀ (u v : ℕ → ℕ) (P : ℕ) (s : ℤ), 0 < P → (s = 1 ∨ s = -1) →
    (∀ i, u i ≤ 1) → (∀ i, v i ≤ 1) → Function.Periodic u P → Function.Periodic v P →
    binaryTail u 0 ∈ Set.Ioo 0 1 → binaryTail v 0 ∈ Set.Ioo 0 1 →
    IntCongr (3 * binaryTail u 0) (3 * binaryTail v 0) →
    IntCongr (3 * binaryTail u 0) (s * (expansionTail 4 v 0 - expansionTail 4 u 0)) →
    binaryTail u 0 = binaryTail v 0

end RokickiConstant.CrossBase
