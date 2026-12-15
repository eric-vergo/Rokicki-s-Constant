/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlopeTargets

/-! # Integral capacity of the two corners -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

/-- At excess `t`, the shifted window comparison loses at most this many cells. -/
def cornerCount (t : ℕ) := (t+1)^2 / 4

/-- The floor is taken before multiplication by the denominator. -/
def floorSlopeLoopLaw : Prop :=
  ∀ (a m : ℕ), 0 < a → a < m →
    ∀ (z : ℕ → Fin 2) (k t : ℕ), 0 < k → ∀ S : Finset (Block k), S.card ≤ k+t →
    ∀ x y u v : ℕ, x < y → u < v →
      word z k x = word z k y → word z k x = word z k u → word z k u = word z k v →
      (∀ i ∈ Icc x y, word z k i ∈ S) → (∀ i ∈ Icc u v, word z k i ∈ S) →
      0 < ∑ i ∈ range (y-x), slopeWeight a m z (x+i) →
      (∑ i ∈ range (v-u), slopeWeight a m z (u+i)) < 0 → k+t ≤ m*cornerCount t

end RokickiConstant.MarkedMoments.Lag.Words.Loops
