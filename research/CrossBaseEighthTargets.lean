/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseThirdTargets

/-! # Restrictions from five predecessors of a zero limit -/

namespace RokickiConstant.CrossBase

/-- Periods dividing eight times an odd number force the fifteenths grid. -/
def oddEighthPeriodRestriction : Prop :=
  ∀ (d : ℕ → ℕ) (L t : ℕ) (r : ℚ), Odd L → (∀ j, d j ≤ 1) →
    (∀ N, ∃ n, ∀ j < N, d (n + j) = 0) → (∀ N, ∃ n, ∀ j < N, d (n + j) = 1) →
    (∃ A : ℤ, (2 : ℝ) ^ t * (4 ^ (8 * L) - 1) * r = A) →
    (3 * binaryTail d 0 + expansionTail 4 d 0 = r ∨
      3 * binaryTail d 0 - expansionTail 4 d 0 = r) →
    ∃ B : ℤ, (2 : ℝ) ^ t * 15 * r = B

/-- Three interior periodic readings satisfying the coupled congruences.
When the last two digit streams differ with period twice an odd number,
the fixed reading agrees with the first one. -/
def coupledCollision : Prop :=
  ∀ (w u v : ℕ → ℕ) (P L : ℕ) (s : ℤ), 0 < P → Odd L → (s = 1 ∨ s = -1) →
    (∀ i, w i ≤ 1) → (∀ i, u i ≤ 1) → (∀ i, v i ≤ 1) →
    Function.Periodic w P → Function.Periodic u P → Function.Periodic v P →
    binaryTail w 0 ∈ Set.Ioo 0 1 → binaryTail u 0 ∈ Set.Ioo 0 1 →
    binaryTail v 0 ∈ Set.Ioo 0 1 → Function.Periodic (fun j ↦ (v j : ℤ) - u j) (2 * L) →
    IntCongr (3 * binaryTail u 0) (3 * binaryTail v 0) →
    IntCongr (3 * binaryTail v 0) (s * (expansionTail 4 v 0 - expansionTail 4 w 0)) →
    IntCongr (3 * (binaryTail v 0 - binaryTail w 0))
      (s * (expansionTail 4 v 0 - expansionTail 4 u 0)) →
    binaryTail w 0 = binaryTail v 0

end RokickiConstant.CrossBase
