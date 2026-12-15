/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandCoeffTargets
import research.PrimeLagBandWindowTargets
import research.RaceProjectionTargets

/-! # Common main term of the mixed and squared projections -/

open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- Correlation restricted to precisely those squarefree moduli selected by the band caps. -/
noncomputable def corr (y h : ℕ) : ℝ :=
  ∑ r ∈ support y, ((μ r:ℝ)^2 / r.totient^2) * ramanujan r h

def covarianceLaw : Prop :=
  ∀ y : ℕ, 2 ≤ y → corr y 0 = test y 20 1 ∧ ∀ h : ℕ,
    anchorMean y (fun _ : Fin 1 ↦ h) = corr y h ∧
    (∑ d ∈ moduli y, divWeight y d *
      ∑ e ∈ moduli y, divWeight y e * crtDensity d e h) = corr y h

def covarianceError : Prop :=
  ∀ y H : ℕ, 2 ≤ y → ∀ (c δ : ℝ) (C : ℕ → ℝ),
    (∀ h ≤ H, |C h - c * corr y h| ≤ δ) →
    |shiftProjection H C - c * test y 20 1| ≤
      (1 + 2 * (H : ℝ)) * δ + 2 * (|c| * (2 * exp 6 * (1 + Real.log (4 * H))))

end RokickiConstant.MarkedMoments.Lag.Band
