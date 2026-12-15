/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapDenseLiftTargets

/-! # A single replacement attaining the critical upper rate -/

open Filter Real
namespace RokickiConstant.GapModel

/-- For each target a single sequence works simultaneously at all c above log 2. -/
def criticalLiftLaw : Prop :=
  ∀ M N : ℕ, 0 < M →
    ∃ a b : ℝ, a < b ∧ ∀ y ∈ Set.Icc a b, ∃ x : ℕ → ℕ,
      StrictMono x ∧ (∀ i < N, x i = primes i) ∧
      (∀ i, primes i ≤ x i ∧ x i ≡ primes i [MOD M]) ∧
      (∀ᶠ i in atTop, (x i : ℝ) ≤ primes i + log i) ∧ HasSum (term x) y ∧
      ∀ c : ℝ, log 2 < c → ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n

end RokickiConstant.GapModel
