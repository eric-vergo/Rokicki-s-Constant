/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.TypicalMultiplicity

/-! # Dyadic collision counts after deleting starts -/

open Real Finset Filter Topology

namespace RokickiConstant.GapWords

/-- Occurrences at the retained starts. The underlying digits stay fixed. -/
def keptCount (d : ℕ → Bit) {K : ℕ} (w : Word K) (S : Finset ℕ) : ℕ :=
  (S.filter fun m ↦ block d K m = w).card

/-- Ordered pairs, including self-pairs, among retained starts. -/
noncomputable def keptPairs (d : ℕ → Bit) (K : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ w : Word K, (keptCount d w S : ℝ) ^ 2

/-- One family of retained samples of relative size tending to one must
work for every positive exponential rate. -/
def trimmedDyadic (d : ℕ → Bit) : Prop :=
  ∃ S : ℕ → Finset ℕ, (∀ j, S j ⊆ range (2 ^ j)) ∧
    Tendsto (fun j ↦ ((2 : ℝ) ^ j - (S j).card) / 2 ^ j) atTop (𝓝 0) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ j : ℕ in atTop, keptPairs d j (S j) ≤ 2 ^ j * exp (c * j)

/-- Exact equivalence to the exceptional-start test and consequent normality. -/
def trimmedDyadicLaw (d : ℕ → Bit) : Prop :=
  (trimmedDyadic d ↔ typicalDyadic d) ∧ (trimmedDyadic d → Normal d)

end RokickiConstant.GapWords
