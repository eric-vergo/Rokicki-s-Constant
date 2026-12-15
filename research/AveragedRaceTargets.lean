/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DuplicateRaceSquare

/-! # An averaged one-sided physical race test -/

open Real Finset Filter Topology
namespace RokickiConstant.DampedRace
open MarkedMoments

/-- Use every ordered pair of shifts, including identical shifts.
First choose the width multiple and the separation. Take N to infinity
with the number of shifts fixed, then let the number of shifts grow. -/
def averagedUpper : Prop :=
  ∀ J : Finset ℕ, J.Nonempty → ∀ K : ℕ, ∃ B ≥ K, ∃ D : ℕ, (∀ j ∈ J, j < D) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      tally J D M (width B N) N 1 ≤ ε

/-- The unsigned contribution at rank lags above T is at most C(B)/T.
Both anchor indices must be below N. -/
def rankTailLaw : Prop :=
  ∀ B : ℕ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ T : ℕ, 0 < T →
    (∑ k ∈ range N with T ≤ k,
      (∑ m ∈ range (N-(k+1)), (overlap (width B N) m (m+(k+1)) : ℝ)) /
        (width B N * (N:ℝ))) ≤ C / T

/-- An equivalence using only ordinary physical overlap, without damping by index lag. -/
def averagedRaceLaw : Prop :=
  rokickiConstant.IsNormal 2 ↔ averagedUpper

end RokickiConstant.DampedRace
