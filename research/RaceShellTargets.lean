/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceLowerBoundTargets

/-! # Short race energy in an index shell of odd primes -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

/-- The signed lead on (x-H,x] from prime indices n through 2n-1. -/
noncomputable def shellLead (n H x : ℕ) : ℝ :=
  ∑ i ∈ range n, if x ∈ Ico (oddPrime (n + i)) (oddPrime (n + i) + H) then
    raceSign (n + i) else 0

/-- Total squared lead over all translates meeting the shell. -/
noncomputable def shellEnergy (n H : ℕ) : ℝ :=
  ∑ x ∈ range (oddPrime (2 * n) + H), shellLead n H x ^ 2

/-- A fixed margin below the limiting lower bound, for every fixed power. -/
def shellLowerBound : Prop :=
  ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, let H := (Nat.log 2 n + 1) ^ A
    (H : ℝ) * n / 4 ≤ shellEnergy n H

/-- The shell analogues of the normalized mixed and square test estimates. -/
def shellTestInput (H : ℕ → ℕ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 / 2 →
    ∃ (D : ℕ → ℝ) (b u v : ℕ → ℕ → ℝ),
      Tendsto D atTop (𝓝 θ) ∧
      Tendsto (fun n ↦ ∑ k ∈ range (H n), |b n k|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        (∑ x ∈ range (oddPrime (2 * n) + H n), shellLead n (H n) x * v n x) /
          (H n * (n : ℝ)) - twistedModel (H n) (D n) (b n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        (∑ x ∈ range (oddPrime (2 * n) + H n), ((u n x)^2 + (v n x)^2)) /
          (H n * (n : ℝ)) - twistedModel (H n) (D n) (b n)) atTop (𝓝 0)

/-- The shell estimates imply the lower bound used for periodic words. -/
def shellTransferLaw : Prop :=
  (∀ A : ℕ, shellTestInput fun n ↦ (Nat.log 2 n + 1) ^ A) → shellLowerBound

end RokickiConstant.MarkedMoments
