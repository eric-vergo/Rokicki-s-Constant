/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRelations

/-! # Irrationality targets for dyadic linear combinations of individual values -/

open Real

namespace RokickiConstant.CrossBase

/-- A rational digit tail of denominator dividing `m * M` whose entire orbit lies strictly
below one half is fixed by `b ^ H` whenever `m ∣ M` and `M ∣ b ^ H - 1`. -/
def sparseGridPeriod : Prop :=
  ∀ b H m M a : ℕ, 2 ≤ b → 0 < H → 0 < m → 0 < M → m ∣ M → M ∣ b ^ H - 1 →
    (∀ j : ℕ, 2 * ((b ^ j * a) % (m * M)) < m * M) → m * M ∣ (b ^ H - 1) * a

/-- The sum and difference with any nonzero dyadic multiple of the sparse-base value
are irrational. Multiplying by a power of two gives the equivalent integer form. -/
def signedDyadicIrrationality : Prop :=
  ∀ k u v m : ℕ, 2 ≤ k → 0 < m →
    Irrational ((2 : ℝ) ^ u * rokickiConstant + m * (2 : ℝ) ^ v *
      rokickiConstantBase (2 ^ k)) ∧
    Irrational ((2 : ℝ) ^ u * rokickiConstant - m * (2 : ℝ) ^ v *
      rokickiConstantBase (2 ^ k))

/-- The first individual sum and difference in bases two and four. -/
def binaryBaseFourIrrationality : Prop :=
  Irrational (rokickiConstant + rokickiConstantBase 4) ∧
    Irrational (rokickiConstant - rokickiConstantBase 4)

/-- For an arbitrary binary word with arbitrarily long runs of both digits, the sum and
difference of its binary and base-`2 ^ k` readings are irrational for every `k ≥ 2`. -/
def unitSlopeIrrationality : Prop := ∀ (d : ℕ → ℕ) (k : ℕ), 2 ≤ k → (∀ j, d j ≤ 1) →
  (∀ L, ∃ n, ∀ j < L, d (n + j) = 0) → (∀ L, ∃ n, ∀ j < L, d (n + j) = 1) →
  Irrational (binaryTail d 0 + expansionTail (2 ^ k) d 0) ∧
    Irrational (binaryTail d 0 - expansionTail (2 ^ k) d 0)

/-- Every signed power-of-two slope at every integer power-of-two base at least four,
for a binary word with arbitrarily long runs of each digit. -/
def powerSlopeIrrationality : Prop := ∀ (d : ℕ → ℕ) (k : ℕ), 2 ≤ k → (∀ j, d j ≤ 1) →
  (∀ L, ∃ n, ∀ j < L, d (n + j) = 0) → (∀ L, ∃ n, ∀ j < L, d (n + j) = 1) →
  ∀ v : ℤ, Irrational (binaryTail d 0 + (2 : ℝ) ^ v * expansionTail (2 ^ k) d 0) ∧
    Irrational (binaryTail d 0 - (2 : ℝ) ^ v * expansionTail (2 ^ k) d 0)

end RokickiConstant.CrossBase
