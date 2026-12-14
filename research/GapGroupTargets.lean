/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapIndex

/-! # Cutting each stage into compressible runs and bounded chains -/

open Finset
namespace RokickiConstant.GapModel.Schedule

variable {M N : ℕ} {h : ℕ → ℕ} (S : Schedule M N h)

/-- Length available for compression at an index. -/
noncomputable def width (a : ℕ) : ℕ := S.J (S.idx a) / 2

/-- An entire chunk of isolated entries fits, with large gaps at both ends. -/
def isolated (a : ℕ) : Prop :=
  a + S.width a ≤ S.cut (S.idx a + 1) ∧
  ∀ i ∈ Ico (a-1) (a+S.width a), 2*S.ceiling a < step primes i

/-- A group either admits full compression, or takes exactly a bounded chain. -/
structure Group (a b : ℕ) : Prop where
  late : S.cut 0 ≤ a
  pos : a < b
  within : b ≤ S.cut (S.idx a + 1)
  full : S.isolated a → b = a + S.width a
  packed : ¬S.isolated a →
    b ≤ a + (S.level (S.idx a)).K ∧
    (∀ i ∈ Ico a (b-1), step primes i ≤ S.B (S.idx a)) ∧
    S.B (S.idx a) < step primes (b-1)

/-- Every group boundary is followed by another group. -/
structure Partition where
  edge : ℕ → ℕ
  first : edge 0 = S.cut 0
  group : ∀ i, S.Group (edge i) (edge (i+1))

def partitionLaw : Prop :=
  ∀ {M N : ℕ} {h : ℕ → ℕ} (S : Schedule M N h), Nonempty S.Partition

end RokickiConstant.GapModel.Schedule
