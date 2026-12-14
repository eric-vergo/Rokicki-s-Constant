/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapVirtual

/-! # Conditions to pass from a partition to a sparse interval of models -/

open Filter
namespace RokickiConstant.GapModel.Schedule.Partition

variable {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} (P : S.Partition)

structure Candidate (x : ℕ → ℕ) : Prop where
  early : ∀ n < S.cut 0, x n = primes n
  output : ∃ d : ℕ → ℕ, ∀ i, S.Output (P.edge i) (P.edge (i+1)) d x

def candidateLaw : Prop :=
  ∀ {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} (P : S.Partition),
    realizes P.Candidate P.baseline S.amplitude ∧
    ∀ x, P.Candidate x → (∀ y : ℝ, HasSum (term x) y → model M N S.ceiling x y) ∧
      ∀ D : ℕ, ∀ᶠ n in atTop, step x n ≤ D ∨ step primes n ≤ D → step x n = step primes n

def countLaw : Prop :=
  ∀ {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} (P : S.Partition),
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ x, P.Candidate x →
      ((edits x primes n : ℝ) + edits (step x) (step primes) n) *
        Real.log (S.ceiling n) ≤ C*n

end RokickiConstant.GapModel.Schedule.Partition
