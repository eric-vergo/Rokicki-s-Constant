/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftTypicalTargets
import research.GapLiftCritical

/-! # Critical replacements with a growing modulus -/

open Filter Finset Real
namespace RokickiConstant.GapModel
open ErdosPrimeSeries

/-- The cutoff for each eventual congruence may depend on its modulus. -/
def wheelOutput (M N : ℕ) (x : ℕ → ℕ) (y : ℝ) : Prop :=
  StrictMono x ∧ (∀ i < N, x i = primes i) ∧
  (∀ i, primes i ≤ x i ∧ x i ≡ primes i [MOD M]) ∧
  (∀ m : ℕ, 0 < m → ∀ᶠ i in atTop, x i ≡ primes i [MOD m]) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ((x i : ℝ) - primes i)*log (log i) ≤ ε*log i) ∧
  HasSum (term x) y ∧ primeEditsNegligible x ∧
  ∀ c : ℝ, log 2 < c → ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n

def wheelIntervalLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ a b : ℝ, a < b ∧
    ∀ y ∈ Set.Icc a b, ∃ x : ℕ → ℕ, wheelOutput M N x y

def wheelRationalLaw : Prop :=
  ∀ M K N : ℕ, 0 < M → ∃ (q : ℚ) (x : ℕ → ℕ),
    wheelOutput M (N+1) x q ∧ x 0 = 2 ∧ primeSeries < q ∧ ¬dyadic (q-primeSeries) ∧
    (∀ i, x i ≡ primes i [MOD 4]) ∧ reading x = Real.rokickiConstant ∧
    (∀ j < K, coordinate x j = Real.primeBitCoordinate j) ∧
    (∀ j, dyadic (coordinate x j - Real.primeBitCoordinate j)) ∧
    (∃ᶠ j in atTop, coordinate x j ≠ Real.primeBitCoordinate j) ∧
    ∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime

/-- Each edit either charges a short gap or closes an interval in which
every earlier edit charges a short gap. -/
def charged (H : ℕ → ℕ) (i : ℕ) : Prop :=
  step primes (i-1) ≤ H i ∨ step primes (i+criticalWidth i-1) ≤ H i

def blocks (H x : ℕ → ℕ) : Prop :=
  ∀ i, x i ≠ primes i → charged H i ∨
    ∃ a, i = a + criticalWidth a - 1 ∧
      ∀ j ∈ Ico a i, x j ≠ primes j → charged H j

def tinyCap (H : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (H i:ℝ)*log (log i) ≤ ε*log i

def chargedRateLaw : Prop :=
  ∀ H x : ℕ → ℕ, tinyCap H → blocks H x →
    ∀ c : ℝ, log 2 < c → ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n

end RokickiConstant.GapModel
