/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagWindow

/-! # The prime-weighted second moment needed at the quadratic lag scale -/

open Filter Real Finset
namespace RokickiConstant.MarkedMoments
namespace Lag

/-- Imaginary part of a shifted Ramanujan test at frequency one quarter. -/
noncomputable def signedTest (n H R : ℕ) :=
  let Y := oddPrime n
  let Z := oddPrime (2*n)
  testWindow Z H turnIm (divisorTest R 1 Y Z (testScale Y Z))

/-- The mixed projection after dropping the negative real square. -/
noncomputable def signedProjection (n H R : ℕ) : ℝ :=
  ∑ x ∈ range (oddPrime (2*n) + H),
    (2 * shellLead n H x * signedTest n H R x - signedTest n H R x ^ 2)

/-- Weight the square by the number of actual primes in each physical window. -/
noncomputable def weightedSquare (n H R : ℕ) : ℝ :=
  ∑ x ∈ range (oddPrime (2*n) + H), (window n H x).card * signedTest n H R x ^ 2

/-- One test at a cutoff small enough that all pair moduli are covered. -/
def sixthProjection : Prop :=
  ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H → (H:ℝ) ≤ (log n)^A →
    ∃ R : ℕ, 0 < R ∧ R ≤ ⌊(n:ℝ)^((1:ℝ)/6)⌋₊ ∧
      H * (n:ℝ) / 8 ≤ signedProjection n H R

/-- The bound must be uniform in the chosen positive Ramanujan cutoff. -/
def weightedSquareLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
    ∀ R : ℕ, 0 < R → R ≤ ⌊(n:ℝ)^((1:ℝ)/6)⌋₊ →
      weightedSquare n (lagWidth n d) R ≤ C * d^2 * lagWidth n d * (n:ℝ)

end Lag

/-- A single absolute constant for both signs and every fixed logarithmic range. -/
def primeLagSquareLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      ∀ a : ℕ, a ≤ 1 → c * n ≤ (d:ℝ)^2 * lagCount n d a

end RokickiConstant.MarkedMoments
