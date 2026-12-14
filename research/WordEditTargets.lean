/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.EditPairThreshold
import Mathlib.InformationTheory.Hamming

/-! # Three concrete comparisons with the initial digit fixed -/

open List

namespace RokickiConstant.GapWords

/-- Unit-cost sequence alignment. Every insertion, deletion and substitution
costs one. Copying a matching digit costs zero. -/
inductive Alignment : List Bit → List Bit → ℕ → Prop where
  | nil : Alignment [] [] 0
  | copy {u v k} (b : Bit) : Alignment u v k → Alignment (b :: u) (b :: v) k
  | replace {u v k} (a b : Bit) : Alignment u v k → Alignment (a :: u) (b :: v) (k + 1)
  | dropLeft {u v k} (a : Bit) : Alignment u v k → Alignment (a :: u) v (k + 1)
  | dropRight {u v k} (b : Bit) : Alignment u v k → Alignment u (b :: v) (k + 1)

/-- The j−1 digits after the initial digit. -/
def suffixBits (d : ℕ → Bit) (j m : ℕ) : List Bit :=
  List.ofFn (block d (j - 1) (m + 1))

/-- At most t unequal coordinates after the first bit. -/
def hammingMatch (d : ℕ → Bit) (t : ℕ → ℕ) (j m n : ℕ) : Prop :=
  d m = d n ∧ hammingDist (block d (j - 1) (m + 1)) (block d (j - 1) (n + 1)) ≤ t j

/-- A single alignment allows at most t operations in total. -/
def alignmentMatch (d : ℕ → Bit) (t : ℕ → ℕ) (j m n : ℕ) : Prop :=
  d m = d n ∧ ∃ k ≤ t j, Alignment (suffixBits d j m) (suffixBits d j n) k

/-- Both suffixes can be padded to the same word by at most t insertions
on each side. Every original digit must survive. -/
def insertionMatch (d : ℕ → Bit) (t : ℕ → ℕ) (j m n : ℕ) : Prop :=
  d m = d n ∧ ∃ z : List Bit, z.length ≤ j - 1 + t j ∧
    suffixBits d j m <+ z ∧ suffixBits d j n <+ z

/-- All three relations admit the comparison principle. -/
def wordEditLaw : Prop :=
  ∀ (d : ℕ → Bit) (t : ℕ → ℕ), (∀ j, 0 < j → t j < j) →
    editComparison d t (hammingMatch d t) ∧ editComparison d t (alignmentMatch d t) ∧
      editComparison d t (insertionMatch d t)

end RokickiConstant.GapWords
