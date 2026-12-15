/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitPairLimitTargets
import Mathlib.Analysis.Fourier.AddCircle

/-! # A candidate angular probability law for the prime series -/

open Filter Topology Real
namespace RokickiConstant

abbrev AngleTest := C(AddCircle (2*π), ℂ)

/-- Average on a turn, normalized by its actual total weight. -/
noncomputable def angleMean (w : ℝ → ℝ) (f : AngleTest) : ℂ :=
  (∫ θ in -π..π, f (θ : AddCircle (2*π)) * (w θ : ℂ)) /
    ((∫ θ in -π..π, w θ : ℝ) : ℂ)

/-- Test against continuous functions on the circle, with angle zero at 1. -/
def angularWeakLimit : Prop :=
  ∀ f : AngleTest,
    Tendsto (fun r : ℝ ↦ angleMean (fun θ ↦ ‖radialF r θ‖^2) f) (𝓝[<] 1)
      (𝓝 ((f 0 + angleMean (fun _ ↦ 1) f) / 2))

/-- This tests pair products at every fixed positive lag. -/
def angularWeakLaw : Prop :=
  angularWeakLimit ↔ ∀ d : ℕ, 0 < d → lagProductMean d (1/4)

end RokickiConstant
