/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitProfileTargets

/-! # Fourier modes of the angular energy of the odd-prime series -/

open Filter Topology Real Finset
namespace RokickiConstant

noncomputable def lagDigit (d i : ℕ) : ℝ := (rokickiDigit i : ℝ) * rokickiDigit (i+d)

/-- Fourier coefficient at frequency d, with angular probability measure. -/
noncomputable def energyMode (r : ℝ) (d : ℕ) : ℂ :=
  (∫ θ in -π..π, Complex.exp (Complex.ofReal (-(θ*(d : ℝ))) *Complex.I) * ((‖radialF r θ‖^2 : ℝ) : ℂ)) /
    (2*π:ℂ)

/-- The extra power two reflects that the first digit occurs at exponent one. -/
def digitFourierLaw : Prop :=
  ∀ (d : ℕ) (r : ℝ), 0 ≤ r → r < 1 →
    energyMode r d = ((r^(d+2) * ∑' i, lagDigit d i * (r^2)^i : ℝ) : ℂ)

/-- One constant works for all fixed positive lags. The radius threshold
may depend on d. The second bound normalizes by the actual total energy. -/
def digitModeLowerLaw (β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ᶠ r : ℝ in 𝓝[<] 1,
    c ≤ (d:ℝ)^β * ((1-r^2)*(energyMode r d).re) ∧
    0 < (energyMode r 0).re ∧ c ≤ (d:ℝ)^β * ((energyMode r d).re / (energyMode r 0).re)

/-- A single radial threshold covers all positive lags up to the stated
power of the logarithm. The constant is independent of the power. -/
def digitUniformModeLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A →
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log (1/(1-r)))^A →
      c ≤ (d:ℝ)^(1+ε) * ((1-r^2)*(energyMode r d).re) ∧
      0 < (energyMode r 0).re ∧ c ≤ (d:ℝ)^(1+ε) * ((energyMode r d).re / (energyMode r 0).re)

/-- Width may shrink more slowly than the radial deficit or stay macroscopic.
Only a lower limit is asserted. -/
def wideArcLaw : Prop :=
  ∀ w : ℝ → ℝ, Tendsto (fun r ↦ w r / (1-r)) (𝓝[<] 1) atTop →
    ∀ c : ℝ, c < 1/2 → ∀ᶠ r : ℝ in 𝓝[<] 1, c < arcMass r (w r) / arcMass r π

end RokickiConstant
