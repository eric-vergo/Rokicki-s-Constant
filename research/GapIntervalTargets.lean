/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapSparseModelTargets

/-! # Exact weighted sums from reassigned binary lifts -/

open Finset Filter
namespace RokickiConstant.GapModel

noncomputable def term (x : ℕ → ℕ) (n : ℕ) : ℝ := x n / (2 : ℝ)^(n+1)

/-- Partial sums need agree only at arbitrarily late group boundaries. -/
def realizes (P : (ℕ → ℕ) → Prop) (z r : ℕ → ℕ) : Prop :=
  ∀ d : ℕ → ℕ, (∀ i, d i ≤ 1) → ∃ x : ℕ → ℕ, P x ∧ (∀ i, x i ≤ 2*primes i) ∧
    ∃ᶠ N in atTop, ∑ i ∈ range N, term x i = ∑ i ∈ range N, term (fun j ↦ z j + r j * d j) i

def intervalLaw : Prop :=
  ∀ (P : (ℕ → ℕ) → Prop) (z r : ℕ → ℕ),
    (∀ i, z i ≤ 2*primes i) → (∀ i, r i ≤ 2*primes i) →
    Monotone r → (∃ i, 0 < r i) → realizes P z r →
    ∃ a b : ℝ, a < b ∧ ∀ y ∈ Set.Icc a b, ∃ x : ℕ → ℕ, P x ∧ HasSum (term x) y

end RokickiConstant.GapModel
