/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.WeightedResidualTargets
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # A search over convergents of positive and negative binary shifts -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- Positive shift n or negative shift k, with one exponent zero.
Both are bounded by the binary depth of the original denominator. -/
def shiftCertificate (x r : ℝ) (D a : ℕ) : Prop :=
  ∃ n k u q i : ℕ, (n = 0 ∨ k = 0) ∧ n ≤ Nat.log 2 D ∧ k ≤ Nat.log 2 D ∧
    0 < u ∧ 0 < q ∧ ¬ 2 ∣ u ∧ ¬ 2 ∣ q ∧ q.Coprime u ∧
    D = 2^n*q ∧ a = 2^k*u ∧ a ≤ D ∧
    let y := (2:ℝ)^n * x / 2^k
    y.convergent i = (u:ℚ)/q ∧ (q:ℝ)^2 * |y - u/(q:ℝ)| ≤ r

/-- Only the forward implication needs the strict Legendre cutoff. -/
def shiftCertificateLaw : Prop :=
  ∀ (x r : ℝ) (D a : ℕ), r < 1/2 →
    (0 < a ∧ a ≤ D ∧ D.Coprime a ∧ weightedResidual x D a ≤ r ↔ shiftCertificate x r D a)

/-- No reduction or continued fraction condition on the input pairs. -/
def residualHits (η : ℝ) : Prop :=
  ∃ᶠ D : ℕ in atTop, ∃ a : ℕ, 0 < a ∧ a ≤ D ∧ weightedResidual rokickiConstant D a ≤ 1/(D:ℝ)^η

/-- The height is the reconstructed reduced denominator. -/
def shiftHits (η : ℝ) : Prop :=
  ∃ᶠ D : ℕ in atTop, ∃ a : ℕ, shiftCertificate rokickiConstant (1/(D:ℝ)^η) D a

def shiftReductionLaw : Prop := ∀ η : ℝ, 0 < η → (residualHits η ↔ shiftHits η)

def shiftTestLaw : Prop := ∀ η : ℝ, 0 < η → shiftHits η → Transcendental ℚ rokickiConstant

end RokickiConstant.MixedPower
