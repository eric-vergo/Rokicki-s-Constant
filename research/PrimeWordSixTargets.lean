/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordShellTargets

/-! # A six-triple lower bound through the logarithmic word scale -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

/-- Each list of at most k+2 length-k words misses many starts. -/
def sixEscapeLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 3 ≤ k → (k:ℝ) ≤ (log n)^A →
      ∀ S : Finset (Fin k → Fin 2), S.card ≤ k+2 →
        exp (c * sqrt (log n)) ≤ (misses n k S : ℝ)

/-- Count complete windows in one shell, including overlaps. -/
def sixLimitLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 3 ≤ k → (2:ℝ)^k ≤ n * exp (-(2*c) * sqrt (log n)) →
      k+3 ≤ #{w : Fin k → Fin 2 | exp (c * sqrt (log n)) ≤ (copies n k w : ℝ)}

def sixAbundanceLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 3 ≤ k → (2:ℝ)^k ≤ (n:ℝ)^γ →
      k+3 ≤ #{w : Fin k → Fin 2 | exp (c * sqrt (log n)) ≤ (copies n k w : ℝ)}

end RokickiConstant.MarkedMoments.Lag.Words
