/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareFrequencyTargets

/-! # Frequencies of dyadic cells across separate even-power populations -/

open Filter Finset Topology
namespace RokickiConstant.EvenSquares

/-- The dyadic cell labelled j at depth k. Endpoints are excluded. -/
def cell (k j m : ℕ) : Prop :=
  (j : ℝ) < 2 ^ k * classMass (2 * m) ∧ 2 ^ k * classMass (2 * m) < (j : ℝ) + 1

/-- The density of a predicate among the first X positive integers. -/
noncomputable def proportion (P : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact (#{i ∈ range X | P (i + 1)} : ℝ) / X

/-- Test the first k retained digits only when they occur before the cutoff prime. -/
def decidedCell (k j N m : ℕ) : Prop :=
  (∀ i < k, Nat.nth (fresh (2 * m)) i < oddPrime (N + k)) ∧ cell k j m

/-- One complete residue system decides this proportion of radices. -/
noncomputable def cellApprox (k j N : ℕ) : ℝ :=
  proportion (decidedCell k j N) (modulus (N + k))

/-- Every dyadic interval has positive limiting mass. Finite exact counts through
N+k odd primes determine this mass to within k divided by the next prime after N. -/
def cellLaw : Prop :=
  ∀ k j : ℕ, j < 2 ^ k → ∃ δ : ℝ, 0 < δ ∧
    Tendsto (proportion (cell k j)) atTop (𝓝 δ) ∧
    Tendsto (cellApprox k j) atTop (𝓝 δ) ∧
    ∀ N, cellApprox k j N ≤ δ ∧ δ ≤ cellApprox k j N + k / (oddPrime N : ℝ)

end RokickiConstant.EvenSquares
