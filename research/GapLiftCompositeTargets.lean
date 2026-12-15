/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftInterval
import research.GapNondyadic

/-! # Composites and changed prime-valued positions in rational readings -/

open Filter Finset Real
namespace RokickiConstant.GapModel
open ErdosPrimeSeries

/-- Count only changed entries that are themselves prime numbers. -/
noncomputable def primeEdits (x : ℕ → ℕ) (n : ℕ) :=
  ((Ico n (2*n)).filter fun i ↦ x i ≠ primes i ∧ (x i).Prime).card

/-- Successes lie strictly below the next prime. A bounded lift suffices
away from successful endpoints, including every one-bit retry. -/
def liftAlternative : Prop :=
  ∀ {M N : ℕ} (P : LiftPlan M N) (d : ℕ → ℕ), (∀ i, d i ≤ 1) →
    ∀ i, P.output d i < primes (i+1) ∨ P.output d i ≤ primes i + (P.B + M)

/-- A single rational target off the translated dyadic grid. As in the critical
upper bound the prefix includes index zero even when N = 0. -/
def compositeLiftLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ (q : ℚ) (x : ℕ → ℕ) (B : ℕ) (C : ℝ),
    StrictMono x ∧ x 0 = 2 ∧ (∀ i < N, x i = primes i) ∧
    (∀ i, primes i ≤ x i ∧ x i ≡ primes i [MOD 4*M]) ∧
    (∀ᶠ i in atTop, (x i : ℝ) ≤ primes i + log i) ∧
    HasSum (term x) (q:ℝ) ∧ primeSeries < q ∧ ¬dyadic (q-primeSeries) ∧
    reading x = Real.rokickiConstant ∧
    (∀ c : ℝ, log 2 < c → ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n) ∧
    (∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime) ∧
    (∀ i, x i ≠ primes i → (x i).Prime → primes (i+1) ≤ x i ∧ x i ≤ primes i + B) ∧
    0 < C ∧ ∀ᶠ n in atTop, primeEdits x n * log n ≤ C*n

end RokickiConstant.GapModel
