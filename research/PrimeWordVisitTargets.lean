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

/-- Two returns to one common word, with both closed walks wholly in the shell. -/
def oppositeIn (n k : ℕ) (S : Finset (Fin k → Fin 2)) : Prop :=
  ∃ x y u v : ℕ, n ≤ x ∧ y+k ≤ 2*n ∧ n ≤ u ∧ v+k ≤ 2*n ∧ x < y ∧ u < v ∧
    primeBlock k x = primeBlock k y ∧ primeBlock k x = primeBlock k u ∧
    primeBlock k u = primeBlock k v ∧
    (∀ i ∈ Icc x y, primeBlock k i ∈ S) ∧ (∀ i ∈ Icc u v, primeBlock k i ∈ S) ∧
    Switch.lead x < Switch.lead y ∧ Switch.lead v < Switch.lead u

/-- A small list which covers enough of the shell must contain opposite returns.
The second alternative controls words occurring at least T times individually. -/
def returnLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → (k:ℝ) ≤ (log n)^A →
      let T := exp (c * sqrt (log n))
      let F := univ.filter fun w : Fin k → Fin 2 ↦ T ≤ (copies n k w:ℝ)
      (∀ S : Finset (Fin k → Fin 2), S.card ≤ 2*k →
        (misses n k S:ℝ) < T → oppositeIn n k S) ∧
      ((2:ℝ)^k ≤ n / T^2 → F.card ≤ 2*k → oppositeIn n k F)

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

/-- Omitted complete starts under the sharp two-return threshold. -/
def sharpLoopEscapeLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ k t : ℕ, t^2+1 < 2*k → (k:ℝ) ≤ (log n)^A →
      ∀ S : Finset (Fin k → Fin 2), S.card ≤ k+t →
        exp (c * sqrt (log n)) ≤ (misses n k S : ℝ)

/-- The sharp excess test near the logarithmic length. -/
def sharpLoopLimitLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k t : ℕ, t^2+1 < 2*k → (2:ℝ)^k ≤ n * exp (-(2*c) * sqrt (log n)) →
      k+t+1 ≤ #{w : Fin k → Fin 2 | exp (c * sqrt (log n)) ≤ (copies n k w : ℝ)}

/-- The least integral excess permitted by the loop bound. -/
noncomputable def gain (k : ℕ) := ⌈sqrt (2*k-1:ℝ)⌉₊

/-- The integral gain up to the square-root logarithmic margin. -/
def sharpRootLimitLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → (2:ℝ)^k ≤ n * exp (-(2*c) * sqrt (log n)) →
      k + gain k ≤ #{w : Fin k → Fin 2 | exp (c * sqrt (log n)) ≤ (copies n k w : ℝ)}

/-- A single positive exponent works for all fixed logarithmic fractions. -/
def sharpRootAbundanceLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 0 < k → (2:ℝ)^k ≤ (n:ℝ)^γ →
      k + gain k ≤ #{w : Fin k → Fin 2 | exp (c * sqrt (log n)) ≤ (copies n k w : ℝ)}

end RokickiConstant.MarkedMoments.Lag.Words
