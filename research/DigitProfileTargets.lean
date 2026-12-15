/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import RokickiConstant.General.GeneratingSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Boundary profile and angular mass of the series defining ρ -/

open Filter Topology Real Finset
namespace RokickiConstant

/-- The density input, indexed by odd primes starting with three. -/
def halfDigitMean : Prop :=
  Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (rokickiDigit k : ℝ)) / n) atTop (𝓝 (1/2))

noncomputable def radialF (r θ : ℝ) : ℂ :=
  digitSeries (r * Complex.exp (θ * Complex.I))

noncomputable def arcMass (r θ : ℝ) : ℝ :=
  ∫ x in -θ..θ, ‖radialF r x‖ ^ 2

/-- Approach the unit circle from the interior on any bounded angular scale. -/
def digitProfileLaw : Prop :=
  ∀ T : ℝ, 0 ≤ T →
    TendstoUniformlyOn (fun r t : ℝ ↦ (1-r : ℝ) * radialF r (t*(1-r)))
      (fun t ↦ 1 / (2*(1-t*Complex.I))) (𝓝[<] 1) (Set.Icc (-T) T)

/-- Exact unnormalized angular integral over a full circle. -/
def digitParsevalLaw : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → arcMass r π = 2*π*(digitSeries ((r:ℂ)^2)).re

/-- The full energy is asymptotic to π / (2(1-r)). -/
def digitEnergyLaw : Prop :=
  Tendsto (fun r : ℝ ↦ (1-r)*arcMass r π) (𝓝[<] 1) (𝓝 (π/2))

/-- The half-width of the arc in radians is T times the radial deficit. -/
def digitArcLaw : Prop :=
  ∀ T : ℝ, 0 ≤ T → Tendsto (fun r : ℝ ↦ arcMass r (T*(1-r)) / arcMass r π)
    (𝓝[<] 1) (𝓝 (arctan T / π))

def digitQuarterLaw : Prop :=
  Tendsto (fun r : ℝ ↦ arcMass r (1-r) / arcMass r π) (𝓝[<] 1) (𝓝 (1/4))

end RokickiConstant
