/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorKernelTargets

/-! # Detecting failure of a nonintegrable physical weight -/

open Finset Filter Topology MeasureTheory
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

/-- The order filter is fixed independently of the stream tested. -/
def detects (w : ℝ → ℝ) (S : Set ℕ) : Prop :=
  ∀ x : ℕ → Bit, Normal x ↔ Tendsto (physicalScore w S x) atTop (𝓝 0)

/-- A prescribed block of zeros near the end of sufficiently large samples forces a
large score. The block occupies a proportion 4/j, with j fixed before taking K large. -/
def zeroBlockLaw : Prop :=
  ∀ w : ℝ → ℝ, admissible w → ¬IntegrableOn w (Set.Ioi 0) →
    ∀ (S : Set ℕ) (q : ℕ), 0 < q → 4*q ∈ S → ∀ j : ℕ, 8 ≤ j →
    ∀ᶠ K : ℕ in atTop, ∀ x : ℕ → Bit, (∀ n ∈ Ico (j*K-4*K) (j*K), x n = 0) →
      1 ≤ physicalScore w S x (j*K)

/-- A normal stream can meet arbitrarily late requests for increasingly sparse zero blocks. -/
def sparseBlocksLaw : Prop :=
  ∀ P : ℕ → ℕ → Prop, (∀ j : ℕ, 8 ≤ j → ∀ᶠ K : ℕ in atTop, P j K) →
    ∃ x : ℕ → Bit, Normal x ∧ ∀ M : ℕ, ∃ j K : ℕ, 8 ≤ j ∧ M ≤ j*K ∧ P j K ∧
      ∀ n ∈ Ico (j*K-4*K) (j*K), x n = 0

/-- Every positive multiple of four allows a sparse perturbation of normal digits. -/
def divergenceLaw : Prop :=
  ∀ w : ℝ → ℝ, admissible w → ¬IntegrableOn w (Set.Ioi 0) →
    ∀ (S : Set ℕ) (q : ℕ), 0 < q → 4*q ∈ S →
      ∃ x : ℕ → Bit, Normal x ∧ ∃ᶠ N in atTop, 1 ≤ physicalScore w S x N

/-- No positive multiple of four means that a bounded kernel cannot detect normality. -/
def missingFourLaw : Prop :=
  ∀ w : ℝ → ℝ, admissible w → ∀ S : Set ℕ,
    (∀ q : ℕ, 0 < q → 4*q ∉ S) → ¬detects w S

/-- The simultaneous criterion for all choices of physical weight and sign orders. -/
def jointLaw : Prop :=
  ∀ w : ℝ → ℝ, admissible w → ∀ S : Set ℕ,
    detects w S ↔ IntegrableOn w (Set.Ioi 0) ∧ meetsMultiples S

end RokickiConstant.PrimeXor
