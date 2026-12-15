/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPowerTargets

/-! # Near-quadratic truncation and an unconditional transfer from measured energy -/

open Finset Filter Real
namespace RokickiConstant.MarkedMoments

/-- Compare the energy with the local count of matches, paying an arbitrary
integral moment on windows with too many primes. -/
def lagPowerCap : Prop :=
  ∀ (s : Finset ℕ) (D M F : ℕ → ℝ) (d T : ℝ) (k : ℕ), 0 ≤ d → 0 < T →
    (∀ i ∈ s, 0 ≤ F i ∧ |D i| ≤ M i ∧ |D i| ≤ d + F i) →
    T^k * ∑ i ∈ s, D i ^ 2 ≤ T^k * s.card * d^2 +
      2 * T^k * T * ∑ i ∈ s, F i + ∑ i ∈ s, M i ^ (k+2)

/-- Before using progression estimates, the allowed index lags extend
as far as the square-root scale, conditional on a measured energy bound. -/
def lagPowerEnergyLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → 32*d^2 ≤ n →
    (lagWidth n d : ℝ) * n / 4 ≤ shellEnergy n (lagWidth n d) →
    c * n ≤ (d:ℝ)^(2+ε) * lagMatches n d

end RokickiConstant.MarkedMoments
