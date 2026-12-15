/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagEvenTargets
import research.RootGridPrefixTargets

/-! # Distance from short-period templates in odd-prime rank -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Template
open Stammer

/-- Local budget for the discrepancy about a freely chosen common mean. -/
def budget (n P : ℕ) (m : ℝ) (f : ℕ → ℝ) : Prop :=
  |m| ≤ 1 ∧ (∀ i, 0 ≤ f i ∧ f i ≤ 2) ∧
    ∀ a b : ℕ, n ≤ a → a ≤ b → b ≤ 2*n →
      |∑ i ∈ Ico a b, (raceSign i - m)| ≤ 4*P + ∑ i ∈ Ico a b, f i

/-- The mean, period parameter and error weights may all vary with the shell. -/
def budgetLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, 0 < P → (P:ℝ) ≤ (log n)^A →
      ∀ m f, budget n P m f → c*n ≤ (P:ℝ)^(1+ε) * ∑ i ∈ Ico n (2*n), f i

/-- The number of wrong digits on the half-open interval of prime indices. -/
noncomputable def errors (n : ℕ) (w : ℕ → ℕ) : ℕ :=
  #{i ∈ Ico n (2*n) | rokickiDigit i ≠ w i}

/-- Only periodicity after the start of the shell is required. -/
def periodicLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, 0 < P → (P:ℝ) ≤ (log n)^A →
      ∀ w : ℕ → ℕ, (∀ i, w i ≤ 1) → (∀ i ≥ n, w (i+P) = w i) →
        c*n ≤ (P:ℝ)^(1+ε) * errors n w

/-- Any preperiod length t ending by n is allowed, including t=n. -/
def gridLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, 0 < P → (P:ℝ) ≤ (log n)^A →
      ∀ (u : ℤ) (t q : ℕ), t ≤ n → 0 < q → 2^P ≡ 1 [MOD q] →
        c*n ≤ (P:ℝ)^(1+ε) * errors n (rootGridDigit u (2^t*q))

end RokickiConstant.MarkedMoments.Lag.Template
