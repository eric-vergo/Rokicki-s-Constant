/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DampedRaceTargets

/-! # One-sided second moments for separated copies of the same marking -/

open Real Finset Filter Topology
namespace RokickiConstant.DampedRace
open MarkedMoments

/-- Two copies, shifted by multiples of D. The anchors stay fixed. -/
noncomputable def duplicate (J : Finset ℕ) (D i j m : ℕ) : ℝ :=
  marked J (m + D*i) * marked J (m + D*j)

/-- An off-diagonal sum over all pairs of the first N odd primes.
The physical overlap counts every integer translate containing both. -/
noncomputable def offDiag (f : ℕ → ℝ) (H N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range N, t ^ (k+1) * ((∑ m ∈ range (N - (k+1)),
    (overlap H m (m+(k+1)) : ℝ) * (f m * f (m+(k+1)))) / (H * (N : ℝ)))

/-- A fixed positive rank weight, with only an upper bound at disjoint copies. -/
def duplicateUpper : Prop :=
  ∀ J : Finset ℕ, J.Nonempty → ∃ D : ℕ, (∀ j ∈ J, j < D) ∧
    ∀ i j : ℕ, i ≠ j → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      offDiag (duplicate J D i j) ((Nat.log 2 N + 1)^2) N (1/3) ≤ ε

/-- The unweighted physical race uses a fixed logarithmic width multiple,
independent of the two shifts and chosen before N grows. -/
def physicalUpper : Prop :=
  ∀ J : Finset ℕ, J.Nonempty → ∀ M : ℕ, ∃ B ≥ M, ∃ D : ℕ, (∀ j ∈ J, j < D) ∧
    ∀ i j : ℕ, i ≠ j → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      offDiag (duplicate J D i j) (width B N) N 1 ≤ ε

/-- Exact equivalence with damping, and sufficiency for ordinary second moments. -/
def duplicateLaw : Prop :=
  (rokickiConstant.IsNormal 2 ↔ duplicateUpper) ∧ (physicalUpper → rokickiConstant.IsNormal 2)

end RokickiConstant.DampedRace
