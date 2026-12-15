/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapIntervalTargets

/-! # A quantitative obstruction to short prime correlations -/

open Filter Finset Real
namespace RokickiConstant.GapModel

/-- Reserve a binary lift of size M at every late index. -/
def liftBaseLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ A B : ℕ, N ≤ A ∧ M ≤ A ∧ B ≤ A ∧ ∃ z : ℕ → ℕ,
    (∀ i ≤ A, z i = primes i) ∧
    (∀ i, primes i ≤ z i ∧ z i ≤ primes i + B ∧ z i ≡ primes i [MOD M]) ∧
    (∀ i ≥ A, z i + 2*M ≤ z (i+1)) ∧
    ∀ i, z (i+1) ≠ primes (i+1) → step primes i ≤ B

/-- A fixed modulus and initial segment, with at most c N / log log N changed
entries on every late shell. The substitutes need only be increasing integers. -/
def fastLiftLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∀ c : ℝ, log 2 < c →
    ∃ a b : ℝ, a < b ∧ ∀ y ∈ Set.Icc a b, ∃ x : ℕ → ℕ,
      StrictMono x ∧ (∀ i < N, x i = primes i) ∧
      (∀ i, primes i ≤ x i ∧ x i ≡ primes i [MOD M]) ∧
      (∀ᶠ i in atTop, (x i : ℝ) ≤ primes i + log i) ∧ HasSum (term x) y ∧
      ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n

/-- Start-dependent events on an arbitrary common set of relative offsets. -/
def sparseOffsetsLaw : Prop :=
  ∀ x : ℕ → ℕ, ∀ c : ℝ, 0 < c →
    (∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n) →
    ∀ D : ℕ → Finset ℕ, (∀ᶠ n in atTop, ∀ d ∈ D n, d ≤ n) →
      Tendsto (fun n ↦ (D n).card / log (log n)) atTop (nhds 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (((Ico n (2*n)).filter fun i ↦ ∃ d ∈ D n, x (i+d) ≠ primes (i+d)).card : ℝ) ≤ ε*n

end RokickiConstant.GapModel
