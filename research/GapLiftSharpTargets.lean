/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftConverseTargets

/-! # Typical targets and individual rational targets -/

open Filter Real MeasureTheory
namespace RokickiConstant.GapModel

/-- All realizations and all constant tolerances on a single full-measure set. -/
def typicalLowerLaw : Prop :=
  ∀ᵐ y : ℝ ∂volume, ∀ x : ℕ → ℕ, HasSum (term x) y →
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, |(x i:ℝ) - primes i| ≤ A*log i) →
    ∀ c : ℝ, c < log 2 → ∃ᶠ n in atTop, c*n < edits x primes n * log (log n)

/-- A single rational replacement with the same complete Rokicki reading,
regardless of whether the original prime sum is rational. -/
def criticalRationalLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ q : ℚ, ∃ x : ℕ → ℕ,
    StrictMono x ∧ x 0 = 2 ∧ (∀ i < N, x i = primes i) ∧
    (∀ i, primes i ≤ x i ∧ x i ≡ primes i [MOD 4*M]) ∧
    (∀ᶠ i in atTop, (x i : ℝ) ≤ primes i + log i) ∧
    HasSum (term x) (q:ℝ) ∧ reading x = Real.rokickiConstant ∧
    ∀ c : ℝ, log 2 < c → ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n

end RokickiConstant.GapModel
