/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeStripReduction

/-! # The critical scale of skipped positions -/

open Real Filter Topology Finset

namespace RokickiConstant.GapWords

/-- Control skipped-position matches on a single family of retained starts. -/
def skipDyadic (d : ℕ → Bit) (s : ℕ → ℕ) : Prop :=
  ∃ S : ℕ → Finset ℕ, (∀ j, S j ⊆ range (2 ^ j)) ∧
    Tendsto (fun j ↦ ((2 : ℝ) ^ j - (S j).card) / 2 ^ j) atTop (𝓝 0) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ j : ℕ in atTop,
      pairCount (S j) (skipMatch d j (s j)) ≤ 2 ^ j * exp (c * j)

/-- The skipped-pair estimate requires and tolerates exactly sublinear
skip budgets once the exact trimmed estimate holds. -/
def skipThresholdLaw : Prop :=
  ∀ (d : ℕ → Bit) (s : ℕ → ℕ), skipDyadic d s ↔
    trimmedDyadic d ∧ Tendsto (fun j ↦ (s j : ℝ) / j) atTop (𝓝 0)

end RokickiConstant.GapWords
