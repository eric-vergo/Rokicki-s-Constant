/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopWindowTargets

/-! # Walks on the observed binary words -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

abbrev Block (j : ℕ) := Fin j → Fin 2

def word (z : ℕ → Fin 2) (j a : ℕ) : Block j := fun i ↦ z (a+i)

def valDigit (z : ℕ → Fin 2) (i : ℕ) := (z i).val

def weight (z : ℕ → Fin 2) (i : ℕ) : ℤ :=
  if valDigit z i = 1 then -1 else 1

/-- Two closed intervals of a binary stream, with opposite sign sums
over their half-open interiors and a common length-k word at the ends. -/
def binaryLoopLaw : Prop :=
  ∀ (z : ℕ → Fin 2) (k t : ℕ), 0 < k → ∀ S : Finset (Block k), S.card ≤ k+t →
    ∀ x y u v : ℕ, x < y → u < v →
      word z k x = word z k y → word z k x = word z k u → word z k u = word z k v →
      (∀ i ∈ Icc x y, word z k i ∈ S) → (∀ i ∈ Icc u v, word z k i ∈ S) →
      0 < ∑ i ∈ range (y-x), weight z (x+i) →
      (∑ i ∈ range (v-u), weight z (u+i)) < 0 → k ≤ 2*t^2+t

/-- Each step is represented by one observed start, so its extension
and overlap are genuine even when the walk is spliced or rotated. -/
structure Walk (z : ℕ → Fin 2) (I : Finset ℕ) (j : ℕ) where
  atStep : ℕ → ℕ
  len : ℕ
  pos : 0 < len
  cycle : Function.Periodic atStep len
  valid : ∀ i, atStep i ∈ I
  link : ∀ i, word z j (atStep i + 1) = word z j (atStep (i+1))

variable {z : ℕ → Fin 2} {I : Finset ℕ} {j : ℕ}

noncomputable def Walk.state (A : Walk z I j) (i : ℕ) := word z j (A.atStep i)
noncomputable def Walk.value (A : Walk z I j) (i : ℕ) := weight z (A.atStep i)
noncomputable def Walk.total (A : Walk z I j) := ∑ i ∈ range A.len, A.value i

/-- Every state except possibly B determines its one-step extension. -/
def uniqueAway (z : ℕ → Fin 2) (I : Finset ℕ) (j : ℕ) (B : Block j) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, word z j x = word z j y → word z j x ≠ B →
    word z (j+1) x = word z (j+1) y

def Walk.firstReturn (A : Walk z I j) (B : Block j) : Prop :=
  A.state 0 = B ∧ ∀ i, 0 < i → i < A.len → A.state i ≠ B

/-- The finite core at a word length with at most one branch. -/
def excursionLaw : Prop :=
  ∀ (z : ℕ → Fin 2) (I : Finset ℕ) (j s : ℕ), 0 < j → (I.image (word z j)).card ≤ j+s →
    ∀ B : Block j, uniqueAway z I j B →
    ∀ A C : Walk z I j, A.firstReturn B → C.firstReturn B →
      0 < A.total → C.total < 0 → j < 2*s^2

/-- Sharp integer bound for opposite signed returns in an arbitrary binary stream. -/
def sharpBinaryLoopLaw : Prop :=
  ∀ (z : ℕ → Fin 2) (k t : ℕ), 0 < k → ∀ S : Finset (Block k), S.card ≤ k+t →
    ∀ x y u v : ℕ, x < y → u < v →
      word z k x = word z k y → word z k x = word z k u → word z k u = word z k v →
      (∀ i ∈ Icc x y, word z k i ∈ S) → (∀ i ∈ Icc u v, word z k i ∈ S) →
      0 < ∑ i ∈ range (y-x), weight z (x+i) →
      (∑ i ∈ range (v-u), weight z (u+i)) < 0 → 2*k ≤ t^2+1

/-- The two excursions use at most the available excess s. -/
def sharpExcursionLaw : Prop :=
  ∀ (z : ℕ → Fin 2) (I : Finset ℕ) (j s : ℕ), 0 < j → (I.image (word z j)).card ≤ j+s →
    ∀ B : Block j, uniqueAway z I j B →
    ∀ A C : Walk z I j, A.firstReturn B → C.firstReturn B →
      0 < A.total → C.total < 0 → 2*j < s^2

end RokickiConstant.MarkedMoments.Lag.Words.Loops
