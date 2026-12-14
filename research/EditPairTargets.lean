/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FreeOffset

/-! # Approximate word matching at fixed input length -/

open Real Finset Filter Topology

namespace RokickiConstant.GapWords

/-- A common anchored subsequence after dropping at most t positions
per side from two fixed words of length j. -/
def commonSubword (d : ℕ → Bit) (j t m n : ℕ) : Prop :=
  skipMatch d (j - t) t m n

/-- Control any specified comparison on almost all dyadic starts. -/
def comparisonDyadic (R : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ S : ℕ → Finset ℕ, (∀ j, S j ⊆ range (2 ^ j)) ∧
    Tendsto (fun j ↦ ((2 : ℝ) ^ j - (S j).card) / 2 ^ j) atTop (𝓝 0) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ j : ℕ in atTop, pairCount (S j) (R j) ≤ 2 ^ j * exp (c * j)

/-- Sufficient conditions include equality before the final t bits.
Necessary conditions include an anchored subsequence of length j−t. -/
def editComparison (d : ℕ → Bit) (t : ℕ → ℕ) (R : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ j, 0 < j → t j < j ∧ ∀ m n,
    (block d (j - t j) m = block d (j - t j) n → R j m n) ∧
    (R j m n → commonSubword d j (t j) m n)

/-- The critical budget is sublinear, uniformly across these comparisons. -/
def editThresholdLaw : Prop :=
  ∀ (d : ℕ → Bit) (t : ℕ → ℕ) (R : ℕ → ℕ → ℕ → Prop), editComparison d t R →
    (comparisonDyadic R ↔ trimmedDyadic d ∧ Tendsto (fun j ↦ (t j : ℝ) / j) atTop (𝓝 0))

end RokickiConstant.GapWords
