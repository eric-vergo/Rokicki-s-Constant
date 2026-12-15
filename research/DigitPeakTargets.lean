/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitFourierTargets

/-! # Strict submaximality of the signed series and localization of the raw peak -/

open Filter Topology
namespace RokickiConstant

/-- A uniform gap below the triangle bound for the series with signs 1−2bₙ. -/
def signedPeakLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ z : ℂ, ‖z‖ = 1 →
    (1-r) * ‖r*z/(1-r*z) - 2*digitSeries (r*z)‖ ≤ 1-c

/-- Every fixed multiple of the radial scale gives a strict gap outside
the corresponding chordal neighborhood of the positive real axis. -/
def rawPeakLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[<] 1,
    ∀ z : ℂ, ‖z‖ = 1 → δ*(1-r) ≤ ‖1-z‖ →
      (1-r) * ‖digitSeries (r*z)‖ ≤ 1/2-c

end RokickiConstant
