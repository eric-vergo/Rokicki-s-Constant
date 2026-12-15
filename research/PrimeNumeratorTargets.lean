/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateSignedTargets
import Mathlib.Data.Nat.BitIndices

/-! # Signed powers in numerators near Rokicki's constant -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Template

/-- Denominator for an initial block of length r and period L. -/
def blockDen (r L : ℕ) : ℕ := 2^r * (2^L - 1)

/-- Count signed terms in the middle half of the L binary places above position r. -/
def manyTerms (c : ℝ) (r L : ℕ) (B : ℤ) : Prop :=
  ∀ (s : Finset ℕ) (σ : ℕ → ℤ), (∀ j ∈ s, |σ j| = 1) →
    B = ∑ j ∈ s, σ j * (2:ℤ)^j →
      c*L ≤ (s ∩ Ico (r+L/4) (r+3*L/4)).card

/-- Both numerators may be rounded. The shift need not have denominator dividing D. -/
def numeratorLaw (x : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∀ (r : ℕ) (a k : ℤ),
    let D : ℝ := blockDen r L
    |rokickiConstant - a/D| ≤ 1/D → |x - k/D| ≤ 1/D → manyTerms c r L (a-k)

/-- Exact rational shifts on compatible denominators and rounded shifts for all r and L. -/
def fixedNumeratorLaw : Prop :=
  ∀ (u : ℤ) (t q : ℕ), 0 < q → q.Coprime 2 → ¬ q ∣ u.natAbs →
    let b : ℕ := 2^t*q
    let x : ℝ := u/(b:ℝ)
    numeratorLaw x ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∀ r : ℕ,
      let D := blockDen r L
      manyTerms c r L (⌊(D:ℝ)*rokickiConstant⌋-⌊(D:ℝ)*x⌋) ∧
        (b ∣ D → ∀ a : ℤ, |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2 →
          manyTerms c r L (a-u*(D/b:ℕ)))

/-- The ordinary binary expansion of the absolute rounded difference. -/
def binaryNumeratorLaw : Prop :=
  ∀ (u : ℤ) (t q : ℕ), 0 < q → q.Coprime 2 → ¬ q ∣ u.natAbs →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∀ r : ℕ,
      let D : ℝ := blockDen r L
      let B := ⌊D*rokickiConstant⌋ - ⌊D*(u/((2:ℝ)^t*q))⌋
      c*L ≤ (B.natAbs.bitIndices.toFinset ∩ Ico (r+L/4) (r+3*L/4)).card

end RokickiConstant.MarkedMoments.Lag.Template
