/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTargets

/-! # Real logarithmic exponents and positive lower density for fixed lags -/

open Finset Filter Real
namespace RokickiConstant.MarkedMoments

/-- Uniformity over integer lags below any fixed nonnegative real power. -/
def primeLagRealLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
    0 < d → (d : ℝ) ≤ (log n)^A → ∀ a : ℕ, a ≤ 1 →
    c * n ≤ (d : ℝ)^4 * lagCount n d a

/-- Positive lower density among prefix starts. Both endpoints are below N. -/
def fixedLagLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a ≤ 1 →
    c * N ≤ (d : ℝ)^4 * (#{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} : ℝ)

/-- Indices 4 through 7 give the primes 13, 17, 19, 23. -/
def lagSample : Prop :=
  lagCount 4 1 0 = 1 ∧ lagCount 4 1 1 = 1 ∧ lagCount 4 2 0 = 0 ∧
  lagCount 4 2 1 = 0 ∧ lagMatches 4 4 = 0

end RokickiConstant.MarkedMoments
