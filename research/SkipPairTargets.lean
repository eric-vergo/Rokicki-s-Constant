/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeStripHeight
import Mathlib.Data.List.NodupEquivFin

/-! # Ordered collisions with a budget for skipped positions -/

open Finset

namespace RokickiConstant.GapWords

/-- Ordered pairs of retained starts meeting the given comparison. -/
noncomputable def pairCount (S : Finset ℕ) (R : ℕ → ℕ → Prop) : ℝ := by
  classical
  exact ∑ m ∈ S, ((S.filter (R m)).card : ℝ)

/-- Keep the first digit and choose j−1 further digits from the next j−1+s
positions in each stream, in order. The budget is per stream. -/
def skipMatch (d : ℕ → Bit) (j s m n : ℕ) : Prop :=
  d m = d n ∧ ∃ f g : Fin (j - 1) ↪o Fin (j - 1 + s),
    ∀ i, d (m + 1 + (f i).val) = d (n + 1 + (g i).val)

/-- At any positive length the skip budget has matching exponential and
subexponential regimes. The bounds include all self-pairs. -/
def skipPairLaw : Prop :=
  ∀ (d : ℕ → Bit) (S : Finset ℕ) (j s : ℕ), 0 < j →
    (∀ t : ℕ, t ≤ s → 2 * t + 1 ≤ j →
      (S.card : ℝ) ^ 2 ≤ 2 ^ (j - t) * pairCount S (skipMatch d j s)) ∧
    pairCount S (skipMatch d j s) ≤
      (Nat.choose (j - 1 + s) s : ℝ) ^ 2 * 2 ^ s * keptPairs d j S

end RokickiConstant.GapWords
