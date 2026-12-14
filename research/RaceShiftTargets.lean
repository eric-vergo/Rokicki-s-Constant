/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RamanujanRaceTargets

/-! # Precision needed from the shifted prime and divisor estimates -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

/-- Normalized triangular projection at frequency one quarter.
At each positive shift C is the average of the two orientations. -/
noncomputable def shiftProjection (H : ℕ) (C : ℕ → ℝ) : ℝ :=
  C 0 + 2 * (∑ j ∈ range H,
    ((H - 2 * (j + 1) : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1) * C (2 * (j + 1))) / H

/-- Only the diagonal, a short absolute sum of divisor coefficients and
a uniform approximation on the visible shifts are required. -/
def shiftInput (H R B : ℕ → ℕ) (c : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (θ : ℝ) : Prop :=
  Tendsto (fun n ↦ c n * ramanujanMain (R n) (B n) 0) atTop (𝓝 θ) ∧
  Tendsto (fun n ↦ |c n| * ∑ k ∈ range (H n),
    |foldedWeight (ramanujanWeight (R n) (B n)) k|) atTop (𝓝 0) ∧
  ∃ δ : ℕ → ℝ, Tendsto (fun n ↦ (1 + 2 * (H n : ℝ)) * δ n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ h ≤ H n,
      |C n h - c n * ramanujanMain (R n) (B n) h| ≤ δ n

/-- The finite accumulated error and its limiting consequence. -/
def raceShiftLaw : Prop :=
  (∀ H R B (c δ : ℝ) (C : ℕ → ℝ),
    (∀ h ≤ H, |C h - c * ramanujanMain R B h| ≤ δ) →
    |shiftProjection H C - c * ramanujanMain R B 0| ≤
      (1 + 2 * (H : ℝ)) * δ +
        2 * (|c| * ∑ k ∈ range H, |foldedWeight (ramanujanWeight R B) k|)) ∧
  (∀ H R B c C θ, shiftInput H R B c C θ →
    Tendsto (fun n ↦ shiftProjection (H n) (C n)) atTop (𝓝 θ))

end RokickiConstant.MarkedMoments
