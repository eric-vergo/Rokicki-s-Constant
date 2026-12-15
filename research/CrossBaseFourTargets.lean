/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLocalWord

/-! # Four parity-independent words and a signed test at doubled indices -/

namespace RokickiConstant.CrossBase.Sync

/-- The word 1000010. Its first five and last four digits each give
an impossible defect at an even start. -/
def has1000010 (d : ℕ → ℕ) (j : ℕ) : Prop :=
  d j = 1 ∧ d (j + 1) = 0 ∧ d (j + 2) = 0 ∧ has0010 d (j + 3)

/-- The union of 0010010, 1101101, 1000010 and 0111101. -/
def fourWords (d : ℕ → ℕ) (j : ℕ) : Prop :=
  obstruction d j ∨ has1000010 d j ∨ has1000010 (fun i ↦ 1 - d i) j

/-- The middle bit of any aligned triple with different outer bits is
determined by the bit at half the starting index and the common sign. -/
def toggleLaw (d : ℕ → ℕ) (s : ℤ) (t : ℕ) : Prop :=
  ∀ i, t ≤ 2 * i → d (2 * i) ≠ d (2 * i + 2) →
    (d i = d (2 * i + 1) ↔ s = 1)

/-- Cyclic eight-bit word, read from the low bit first. -/
def word8 (x i : ℕ) : ℕ := x / 2 ^ (i % 8) % 2

/-- Every six-bit block has a cyclic extension passing the absolute
defect test. This makes no assertion about signed corrections. -/
def sixBitExtensions : Prop :=
  ∀ x : Fin 64, ∃ y : Fin 256, ∃ p : Fin 2,
    (∀ j : Fin 6, word8 y.val (p.val + j.val) = x.val / 2 ^ j.val % 2) ∧
    ∀ i, |defect (word8 y.val) i| ≤ 1

end RokickiConstant.CrossBase.Sync
