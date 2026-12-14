/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShellProgressionTargets
import Mathlib.Data.Int.CardIntervalMod

/-! # Counting shifted divisibility tests on a bounded physical interval -/

open Finset

namespace RokickiConstant.MarkedMoments

/-- Both positions lie in [Y,Z). The main term uses the full interval length.
The condition on h is automatic eventually at the intended widths. -/
def raceLatticeLaw : Prop :=
  ∀ (Y Z d e h : ℕ), 0 < d → 0 < e → Y + h ≤ Z →
    |(#{i ∈ Ico Y (Z-h) | d ∣ i ∧ e ∣ i+h} : ℝ) -
      (Z - Y : ℕ) * crtDensity d e h| ≤ 1 + (h : ℝ)

/-- Both orientations have the same density, including moduli sharing factors. -/
def squareErrorLaw : Prop :=
  ∀ (n Y Z d e h : ℕ) (c : ℝ), 0 < d → 0 < e → Y + h ≤ Z → Z ≤ oddPrime (2*n) →
    squareError n Y Z c (c^2 * (Z - Y : ℕ) / n) h d e ≤
      c^2 * (1 + (h : ℝ)) / n

end RokickiConstant.MarkedMoments
