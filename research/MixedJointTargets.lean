/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedSpacingTargets

/-! # Two-point exclusion across the full binary–ternary quadrant -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- No lower bound on either exponent. Precision k is measured in blocks
of four bits. The ternary depth is arbitrary. -/
def paddedSpacingLaw : Prop :=
  ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n m a d e : ℕ, n ≤ C*k → closeOffsets k a d e →
    shiftHit n (m+d) (1 / (2:ℝ)^(4*k)) →
    shiftHit (n+a) (m+e) (1 / (2:ℝ)^(4*k)) →
    a = 0 ∧ d = e

/-- The denominator grows exponentially in either exponent. -/
def jointSizeLaw : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ n m : ℕ, H ≤ max n m →
    (2:ℝ)^((H:ℝ)/2) ≤ |(2:ℝ)^n - 3^m|

/-- The lower left corner of the box has height H. For all sufficiently
large H either axis is allowed. The cutoff is uniform in both coordinates. -/
def jointSpacingLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop, ∀ n m a d e : ℕ, H = max n m →
    closeOffsets ⌊δ*H/8⌋₊ a d e →
    shiftHit n (m+d) (1 / |(2:ℝ)^n - 3^(m+d)|^δ) →
    shiftHit (n+a) (m+e) (1 / |(2:ℝ)^(n+a) - 3^(m+e)|^δ) →
    a = 0 ∧ d = e

end RokickiConstant.MixedPower
