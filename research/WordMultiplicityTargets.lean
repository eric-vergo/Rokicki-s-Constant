/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicCollision

/-! # High multiplicities measured over starts -/

open Real Finset Filter Topology

namespace RokickiConstant.GapWords

/-- Number of starts whose word occurs more than T times among all N starts. -/
noncomputable def heavyStarts (d : ℕ → Bit) (K N : ℕ) (T : ℝ) : ℕ :=
  ((range N).filter fun m ↦ T < (count d (block d K m) N : ℝ)).card

/-- For every positive exponential threshold, the exceptional fraction of starts
at the dyadic samples vanishes. -/
def typicalDyadic (d : ℕ → Bit) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun j : ℕ ↦
    (heavyStarts d j (2 ^ j) (exp (c * j)) : ℝ) / (2 : ℝ) ^ j) atTop (𝓝 0)

/-- A block bias forces many starts into high-multiplicity words. -/
def heavyStartsLaw (d : ℕ → Bit) : Prop :=
  ∀ (L : ℕ) (a : Word L) (N M K : ℕ) (δ T : ℝ), M * L ≤ K → 0 < N → 0 < δ → δ ≤ 1 →
    4 * L * M ≤ δ * N → δ ≤ |(count d a N : ℝ) / N - 1 / 2 ^ L| →
    64 ≤ δ ^ 2 * M → 0 ≤ T → T * 2 ^ K ≤ N * exp (δ ^ 2 * M / 128) →
    δ * N / 8 ≤ heavyStarts d K N T

/-- Test a possibly slowly diverging length function at all sample sizes.
The threshold is relative to the mean count per possible word. -/
def typicalDiagonal (d : ℕ → Bit) (k : ℕ → ℕ) : Prop :=
  Tendsto k atTop atTop ∧ ∀ c : ℝ, 0 < c → Tendsto (fun N : ℕ ↦
    (heavyStarts d (k N) N (N * exp (c * k N) / 2 ^ k N) : ℝ) / N) atTop (𝓝 0)

end RokickiConstant.GapWords
