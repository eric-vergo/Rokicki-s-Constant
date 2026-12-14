/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapGroup
import research.GapLift
import research.GapIntervalTargets

/-! # Exact realization of one choice of binary lifts on the whole partition -/

open Finset
namespace RokickiConstant.GapModel.Schedule

variable {M N : ℕ} {h : ℕ → ℕ} (S : Schedule M N h)

noncomputable def amplitude (n : ℕ) :=
  if S.cut 0 ≤ n then (S.level (S.idx n)).lift else 0

noncomputable def modulus (n : ℕ) := M * Nat.factorial (S.B (S.idx n))

noncomputable def anchor (a : ℕ) := (S.level (S.idx a)).z a

open Classical in
noncomputable def lower (a n : ℕ) :=
  if S.isolated a then primes n else S.anchor a + (primes n - primes a)

/-- On a packed group the entire chain translates, preserving its internal gaps.
On an isolated chunk the only possible edit is at its final index. -/
structure Output (a b : ℕ) (d x : ℕ → ℕ) : Prop where
  isolated : S.isolated a → ∃ t : ℕ, S.modulus a ∣ t ∧ t ≤ S.ceiling a ∧
    ∀ n ∈ Ico a b, x n = primes n + if n+1 = b then t else 0
  packed : ¬S.isolated a → ∃ t : ℕ, S.modulus a ∣ t ∧ t ≤ S.amplitude a ∧
    ∀ n ∈ Ico a b, x n = S.anchor a + (primes n - primes a) + t
  weighted : ∑ n ∈ Ico a b, term x n =
    ∑ n ∈ Ico a b, term (fun i ↦ S.lower a i + S.amplitude i * d i) n

def outputLaw : Prop :=
  ∀ {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} (P : S.Partition) (d : ℕ → ℕ),
    (∀ i, d i ≤ 1) → ∃ x : ℕ → ℕ, (∀ i < S.cut 0, x i = primes i) ∧
      ∀ i, S.Output (P.edge i) (P.edge (i+1)) d x

end RokickiConstant.GapModel.Schedule
