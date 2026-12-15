/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchDyadicTargets

/-! # Numerators on a grid close to a power of two -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower

/-- Bit i after the point in the magnitude divided by 2^J, provided i < J. -/
def digit (B : ℤ) (J i : ℕ) : ℕ := B.natAbs / 2^(J-(i+1)) % 2

/-- Ordinary-bit discrepancy and the cost of every signed binary expansion
in the same exponent band [J−2n,J−n). -/
def complexity (C c d : ℝ) (n J : ℕ) (B : ℤ) : Prop :=
  (∀ i ∈ Ico n (2*n), digit B J i =
    if B < 0 then 1 - rokickiDigit i else rokickiDigit i) ∧
  |2 * (∑ j ∈ range n, (digit B J (n+j) : ℝ)) - n| ≤ C*n*exp (-c*sqrt (log n)) ∧
  ∀ (s : Finset ℕ) (σ : ℕ → ℤ), (∀ j ∈ s, |σ j| = 1) →
    B = ∑ j ∈ s, σ j * (2:ℤ)^j →
      exp (d*sqrt (log n)) ≤ 2 * ((s ∩ Ico (J-2*n) (J-n)).card : ℝ)

/-- Both sides of the nearest power are allowed. -/
def near (D J L : ℕ) : Prop :=
  0 < D ∧ L ≤ J ∧ |(D:ℝ) - 2^J| ≤ 2^(J-L)

/-- Uniform over the denominator and rounded numerators, without reduction. -/
def nearPowerLaw : Prop :=
  ∃ C c d : ℝ, 0 < C ∧ 0 < c ∧ 0 < d ∧ ∀ᶠ L : ℕ in atTop,
    ∀ J D : ℕ, near D J L →
      (∀ a : ℤ, |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ) → complexity C c d (L/3) J a) ∧
      complexity C c d (L/3) J ⌊(D:ℝ)*rokickiConstant⌋ ∧
      ∀ (u : ℤ) (t : ℕ), t ≤ L/3 → |u/(2:ℝ)^t| ≤ 1 → ∀ a k : ℤ,
        |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ) → |u/(2:ℝ)^t - k/(D:ℝ)| ≤ 1/(D:ℝ) →
          complexity C c d (L/3) J (a-k)

end RokickiConstant.MarkedMoments.Lag.NearPower
