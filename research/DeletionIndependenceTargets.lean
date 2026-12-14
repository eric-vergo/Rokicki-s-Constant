/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SparseDeletionTargets
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-! # Algebraically independent differences of deterministic prime subsequences -/

open Filter Topology
namespace RokickiConstant.SparseDeletion

/-- Rational truncations converging faster than every fixed power of the
common denominator. The exponent in the denominator is n-dependent. -/
def fastGrid {ι : Type*} (x : ι → ℝ) (y : ℕ → ι → ℝ) (e : ℕ → ℕ) : Prop :=
  (∀ n i, ∃ z : ℤ, 2 ^ e n * y n i = z) ∧
  ∀ i (D : ℕ), Tendsto (fun n ↦ (2 : ℝ) ^ (D * e n) * (y n i - x i)) atTop (𝓝 0)

/-- Every coordinate changes alone infinitely often in each finite projection. -/
def individualSteps {ι : Type*} (y : ℕ → ι → ℝ) : Prop :=
  ∀ S : Set ι, S.Finite → ∀ i ∈ S, ∃ᶠ n in atTop,
    y (n + 1) i ≠ y n i ∧ ∀ j ∈ S, j ≠ i → y (n + 1) j = y n j

def independentGridLaw : Prop :=
  ∀ {ι : Type} (x : ι → ℝ) (y : ℕ → ι → ℝ) (e : ℕ → ℕ),
    fastGrid x y e → individualSteps y → AlgebraicIndependent ℚ x

/-- The real read from the prime digits at strictly increasing retained indices. -/
noncomputable def primeReading (s : ℕ → ℕ) : ℝ :=
  binaryTail (Real.rokickiDigit ∘ s) 0

/-- A common baseline and countably many sparse subsequences. Their differences
from the baseline are algebraically independent. Every pair difference is Liouville. -/
def primeDeletionLaw : Prop :=
  ∃ (b : ℕ → ℕ) (s : ℕ → ℕ → ℕ), Sparse b ∧ (∀ i, Sparse (s i)) ∧
    AlgebraicIndependent ℚ (fun i ↦ primeReading (s i) - primeReading b) ∧
    (∀ i, Liouville (primeReading (s i) - primeReading b)) ∧
    ∀ i j, i ≠ j → Liouville (primeReading (s i) - primeReading (s j))

end RokickiConstant.SparseDeletion
