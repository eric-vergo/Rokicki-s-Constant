/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedPowerTargets

/-! # Spacing of small binary–ternary returns of the original real value -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- A hit at a signed multiplier. Either sign is allowed. -/
def shiftHit (n m : ℕ) (r : ℝ) : Prop :=
  ∃ a : ℤ, |((2:ℝ)^n - 3^m) * rokickiConstant - a| ≤ r

/-- The two points have offsets (0,d), (a,e) from their componentwise minimum.
The second branch includes a polynomial range of shifts at fixed ternary depth. -/
def closeOffsets (n a d e : ℕ) : Prop :=
  (d = 0 ∨ e = 0) ∧ 3^d ≤ n ∧ 3^e ≤ n ∧
    ((2^a * 3^d)^7 ≤ n ∧ (3^e)^7 ≤ n ∨ (d = 0 ∧ e = 0 ∧ a^7 ≤ n))

/-- At any fixed exponential precision in the binary depth, only coincidence
is possible for close offsets, uniformly even over unbounded ternary depths. -/
def shiftSpacingLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ m a d e : ℕ, closeOffsets n a d e →
    shiftHit n (m+d) (1 / (2:ℝ)^(δ*n)) →
    shiftHit (n+a) (m+e) (1 / (2:ℝ)^(δ*(n+a : ℝ))) →
    a = 0 ∧ d = e

/-- A uniform lower bound on the absolute difference of the multipliers. -/
def shiftSizeLaw : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (2:ℝ)^((n:ℝ)/2) ≤ |(2:ℝ)^n - 3^m|

/-- The same spacing for the exact multiplier-based tolerance of mixed returns. -/
def returnSpacingLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ m a d e : ℕ, closeOffsets n a d e →
    shiftHit n (m+d) (1 / |(2:ℝ)^n - 3^(m+d)|^δ) →
    shiftHit (n+a) (m+e) (1 / |(2:ℝ)^(n+a) - 3^(m+e)|^δ) →
    a = 0 ∧ d = e

end RokickiConstant.MixedPower
