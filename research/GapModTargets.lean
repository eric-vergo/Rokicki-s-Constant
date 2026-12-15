/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelControls
import research.PrimeMovingTuple

/-! # A moving congruence imposed at every index -/

open Finset Filter Real MeasureTheory
namespace RokickiConstant.GapModel
namespace MovingMod

/-- The index n ranges over all integers in [0,X), even when a is not zero. -/
def translatesLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ a : ℕ,
    (((range X).filter fun n ↦ (a+n).Prime).card:ℝ) * log X ≤ C*X

/-- Uniform span at the required scale. Only the requirement for the
upper construction, not a claim that the actual primes always satisfy it. -/
def room (Q : ℕ → ℕ) : Prop :=
  ∃ B : ℕ → ℕ, tinyCap B ∧ ∀ᶠ i : ℕ in atTop, ∀ j ≤ i,
    primes j + 4*Q i*(i-j) ≤ primes i + B i

def small (Q : ℕ → ℕ) (c : ℝ) :=
  ∀ᶠ i : ℕ in atTop, (Q i:ℝ) ≤ c*log (log i)

def output (Q : ℕ → ℕ) (N : ℕ) (r : ℝ) (x : ℕ → ℕ) (y : ℝ) : Prop :=
  StrictMono x ∧ (∀ i ≤ N, x i = primes i) ∧ (∀ i, primes i ≤ x i) ∧
    (∀ i, x i ≡ primes i [MOD Q i]) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ((x i:ℝ)-primes i)*log (log i) ≤ ε*log i) ∧
    HasSum (term x) y ∧ primeEditsNegligible x ∧
    ∀ t : ℝ, r < t → ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ t*n

def interval (Q : ℕ → ℕ) (r : ℝ) : Prop :=
  ∀ N : ℕ, ∃ l u : ℝ, l < u ∧ ∀ y ∈ Set.Icc l u, ∃ x, output Q N r x y

def benchmarkLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ Q : ℕ → ℕ, Monotone Q → (∀ i, 0 < Q i) →
    small Q c → room Q ∧ interval Q (log 2)

/-- A sufficient displacement budget for the power scale, allowing
one extra logarithm so it includes the slower benchmark at θ=0. -/
def powerLaw : Prop :=
  ∀ Q : ℕ → ℕ, Monotone Q → (∀ i, 0 < Q i) → room Q →
    ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop,
        (Q i:ℝ) ≤ C*log (log i)*exp (θ*log (log i))) →
      interval Q (log 2 / (1-θ))

def targets (Q : ℕ → ℕ) (r : ℝ) : Set ℝ :=
  {y | ∃ x : ℕ → ℕ, HasSum (term x) y ∧
    (∀ᶠ i in atTop, x i ≡ primes i [MOD Q i]) ∧
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, |(x i:ℝ)-primes i| ≤ A*log i) ∧
    ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ r*n}

def converseLaw : Prop :=
  ∀ Q : ℕ → ℕ, ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
    (∀ a : ℝ, a < θ → ∀ᶠ i : ℕ in atTop, a * log (log i) ≤ log (Q i)) →
    ∀ r : ℝ, 0 ≤ r → r < log 2 / (1-θ) → volume (targets Q r) = 0

end MovingMod

end RokickiConstant.GapModel
