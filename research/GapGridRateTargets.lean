/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridQuiet

/-! # Edit cost of a single rational correction -/

open Filter Real
namespace RokickiConstant.GapModel.MovingMod
open LiftCount ErdosPrimeSeries

/-- Infinitely many positive edits, with no divisibility condition. -/
def logarithmicRaises (x : ℕ → ℕ) : Prop :=
  raised x ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ i : ℕ in atTop, |(x i:ℝ)-primes i| ≤ A*log i

/-- The denominator affects only an additive term. The extra unit
allows a final unchanged run extending to the end of the shell. -/
def shellCostLaw : Prop :=
  ∀ x : ℕ → ℕ, ∀ u : ℝ, HasSum (term x) u → ∀ r : ℚ, u-primeSeries = r →
    ∀ A : ℝ, 0 < A → ∀ n : ℕ, 0 < n →
    (∀ i ≥ n, primes i ≤ x i ∧ |(x i:ℝ)-primes i| ≤ A*log i) →
    (∃ᶠ i in atTop, primes i < x i) →
    n*log 2 ≤ ((edits x primes n:ℝ)+1)*(log (r.den*A*(log (2*n)+1))+log 2)

/-- Every individual rational correction costs at least log 2 in
the lower shell rate. No distributional or cluster hypothesis. -/
def individualRateLaw : Prop :=
  ∀ x : ℕ → ℕ, ∀ u : ℝ, HasSum (term x) u → logarithmicRaises x →
    ∀ r : ℚ, u-primeSeries = r → ∀ c : ℝ, c < log 2 →
      ∀ᶠ n : ℕ in atTop, c*n ≤ (edits x primes n:ℝ)*log (log n)

def belowRateLaw : Prop :=
  (∃ (x : ℕ → ℕ) (u : ℚ) (c : ℝ), HasSum (term x) (u:ℝ) ∧ logarithmicRaises x ∧
    c < log 2 ∧ ∃ᶠ n : ℕ in atTop, (edits x primes n:ℝ)*log (log n) < c*n) →
      Irrational primeSeries

end RokickiConstant.GapModel.MovingMod
