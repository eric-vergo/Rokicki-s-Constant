/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopTargets

/-! # A square-root gain over length in shell word counts -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

/-- No list of k+t words covers almost all starts up to polylogarithmic lengths
at the indicated scale whenever k exceeds the loop threshold. -/
def loopEscapeLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ k t : ℕ, 2*t^2+t < k → (k:ℝ) ≤ (log n)^A →
      ∀ S : Finset (Fin k → Fin 2), S.card ≤ k+t →
        exp (c * sqrt (log n)) ≤ (misses n k S : ℝ)

/-- For every admissible excess, the next word is itself frequent. -/
def loopLimitLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k t : ℕ, 2*t^2+t < k → (2:ℝ)^k ≤ n * exp (-(2*c) * sqrt (log n)) →
      k+t+1 ≤ #{w : Fin k → Fin 2 | exp (c * sqrt (log n)) ≤ (copies n k w : ℝ)}

/-- One exponent works for all fixed fractions of the logarithmic length. -/
def rootAbundanceLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → (2:ℝ)^k ≤ (n:ℝ)^γ →
      k + sqrt (k/3:ℝ) ≤
        (#{w : Fin k → Fin 2 | exp (c * sqrt (log n)) ≤ (copies n k w : ℝ)} : ℝ)

end RokickiConstant.MarkedMoments.Lag.Words
