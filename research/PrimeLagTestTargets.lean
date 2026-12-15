/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagAnchorTargets

/-! # Finite prime correlations with two divisor tests -/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag

/-- The coefficient after restricting to squarefree moduli. -/
noncomputable def beta (r d : ℕ) := (μ d:ℝ) * d / r.totient

/-- Apply both divisor expansions to any function of the two divisors. -/
noncomputable def twoTests (R : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ r ∈ squarefreeRange R, ∑ s ∈ squarefreeRange R,
    ∑ d ∈ r.divisors, ∑ e ∈ s.divisors, beta r d * beta s e * f d e

/-- Repeated-modulus cost and the interval truncations give a uniform error. -/
def twoTestErrorLaw : Prop :=
  ∀ R H Q Y Z : ℕ, R^2 ≤ Q → Q < Y → H ≤ Y →
    ∀ E : ℕ → ℝ, (∀ m, 0 ≤ E m) →
      (∀ m ∈ squarefreeRange Q, primeDiscrepancy Y Z m (E m)) →
    ∀ a b : ℕ, a ≤ H → b ≤ H → ∀ right : Bool, ∀ c : ℝ,
      |(∑ p ∈ intervalPrimes Y Z, divisorTest R 1 Y Z c (offset right p a) *
        divisorTest R 1 Y Z c (offset right p b)) -
        c^2 * (intervalPrimes Y Z).card * mainPair R a b| ≤
      c^2 * ramanujanMain R 1 0 ^ 4 *
        ((∑ m ∈ squarefreeRange Q, (divisorsCount m:ℝ)^2 * E m) + 2 * H * R^2)

end RokickiConstant.MarkedMoments.Lag
