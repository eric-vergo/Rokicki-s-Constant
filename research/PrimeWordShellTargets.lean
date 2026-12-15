/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchTargets
import RokickiConstant.General.PrimeBlocks

/-! # Frequent words entirely inside a shell of odd-prime ranks -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words

/-- For positive length, both the first and last digit must lie in [n,2n). -/
def starts (n k : ℕ) := Ico n (2*n+1-k)

noncomputable def copies (n k : ℕ) (w : Fin k → Fin 2) : ℕ :=
  #{i ∈ starts n k | primeBlock k i = w}

noncomputable def misses (n k : ℕ) (S : Finset (Fin k → Fin 2)) : ℕ :=
  #{i ∈ starts n k | primeBlock k i ∉ S}

/-- Every list of at most k length-k words misses many complete windows. -/
def escapeLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → (k:ℝ) ≤ (log n)^A →
      ∀ S : Finset (Fin k → Fin 2), S.card ≤ k →
        exp (c * sqrt (log n)) ≤ (misses n k S : ℝ)

/-- The support in one shell, without selecting a multiplicity threshold. -/
def supportLaw : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → (k:ℝ) ≤ (log n)^A →
      k+1 ≤ ((starts n k).image (primeBlock k)).card

/-- The gap below the binary counting limit need only have square-root logarithmic size. -/
def nearLimitLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → (2:ℝ)^k ≤ n * exp (-(2*c) * sqrt (log n)) →
      k+1 ≤ #{w : Fin k → Fin 2 | exp (c * sqrt (log n)) ≤ (copies n k w : ℝ)}

/-- Multiplicities are per word. The set of frequent words can depend on the shell. -/
def abundanceLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → (2:ℝ)^k ≤ (n:ℝ)^γ →
      k+1 ≤ #{w : Fin k → Fin 2 | exp (c * sqrt (log n)) ≤ (copies n k w : ℝ)}

end RokickiConstant.MarkedMoments.Lag.Words
