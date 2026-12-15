/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitLagPolynomial

/-! # Integrated angular products of a bounded real stream -/

open Filter Topology Finset Real
open scoped ComplexConjugate
namespace RokickiConstant.Angular

noncomputable def weightedSeries (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n, (a n : ℂ) * z^(n+1)

/-- Integrate one angle at a time with probability measure on each turn.
The terminal factor uses the sum of the angles accumulated in t. -/
noncomputable def turnProduct (F : ℂ → ℂ) (r : ℝ) : List ℕ → ℝ → ℂ
  | [], t => conj (F (r * Complex.exp (t * Complex.I)))
  | u :: us, t =>
      (∫ θ in -π..π, Complex.exp (Complex.ofReal (-(θ*(u:ℝ))) * Complex.I) *
        F (r * Complex.exp (θ * Complex.I)) * turnProduct F r us (t+θ)) / (2*π:ℂ)

/-- For offsets J containing zero the order is |J| and the dimension is |J|−1. -/
noncomputable def productMode (F : ℂ → ℂ) (J : Finset ℕ) (r : ℝ) : ℂ :=
  ((1-r^J.card : ℝ) : ℂ) * turnProduct F r (J.erase 0).toList 0

def turnProductLaw : Prop :=
  ∀ (a : ℕ → ℝ), (∀ n, |a n| ≤ 1) → ∀ (J : Finset ℕ), 0 ∈ J →
    ∀ r : ℝ, 0 ≤ r → r < 1 →
      productMode (weightedSeries a) J r =
        (((1-r^J.card) * r^(J.card + ∑ u ∈ J, u) *
          ∑' n, (∏ u ∈ J, a (n+u)) * (r^J.card)^n : ℝ) : ℂ)

end RokickiConstant.Angular
