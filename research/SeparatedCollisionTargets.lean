/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.TrimmedCollision

/-! # Ordered pairs of disjoint intervals after deleting starts -/

open Real Finset Filter Topology

namespace RokickiConstant.GapWords

/-- Equal words at ordered retained starts with disjoint index intervals. -/
noncomputable def separatedPairs (d : ℕ → Bit) (K : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ m ∈ S, ((S.filter fun n ↦ block d K n = block d K m ∧
    (m + K ≤ n ∨ n + K ≤ m)).card : ℝ)

/-- Only comparisons of disjoint words enter this condition. -/
def separatedDyadic (d : ℕ → Bit) : Prop :=
  ∃ S : ℕ → Finset ℕ, (∀ j, S j ⊆ range (2 ^ j)) ∧
    Tendsto (fun j ↦ ((2 : ℝ) ^ j - (S j).card) / 2 ^ j) atTop (𝓝 0) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ j : ℕ in atTop, separatedPairs d j (S j) ≤ 2 ^ j * exp (c * j)

/-- Disjoint pairs suffice at the same dyadic samples. -/
def separatedDyadicLaw (d : ℕ → Bit) : Prop :=
  (separatedDyadic d ↔ trimmedDyadic d) ∧ (separatedDyadic d → Normal d)

end RokickiConstant.GapWords
