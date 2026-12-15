/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopWindowTargets

/-! # Walks on the observed prime words -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

abbrev Block (j : ℕ) := Fin j → Fin 2

noncomputable def weight (i : ℕ) : ℤ :=
  if Real.rokickiDigit i = 1 then -1 else 1

/-- Each step is represented by one observed start, so its extension
and overlap are genuine even when the walk is spliced or rotated. -/
structure Walk (I : Finset ℕ) (j : ℕ) where
  atStep : ℕ → ℕ
  len : ℕ
  pos : 0 < len
  cycle : Function.Periodic atStep len
  valid : ∀ i, atStep i ∈ I
  link : ∀ i, primeBlock j (atStep i + 1) = primeBlock j (atStep (i+1))

variable {I : Finset ℕ} {j : ℕ}

noncomputable def Walk.state (A : Walk I j) (i : ℕ) := primeBlock j (A.atStep i)
noncomputable def Walk.value (A : Walk I j) (i : ℕ) := weight (A.atStep i)
noncomputable def Walk.total (A : Walk I j) := ∑ i ∈ range A.len, A.value i

/-- Every state except possibly B determines its one-step extension. -/
def uniqueAway (I : Finset ℕ) (j : ℕ) (B : Block j) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, primeBlock j x = primeBlock j y → primeBlock j x ≠ B →
    primeBlock (j+1) x = primeBlock (j+1) y

def Walk.firstReturn (A : Walk I j) (B : Block j) : Prop :=
  A.state 0 = B ∧ ∀ i, 0 < i → i < A.len → A.state i ≠ B

/-- The finite core at a word length with at most one branch. -/
def excursionLaw : Prop :=
  ∀ (I : Finset ℕ) (j s : ℕ), 0 < j → (I.image (primeBlock j)).card ≤ j+s →
    ∀ B : Block j, uniqueAway I j B →
    ∀ A C : Walk I j, A.firstReturn B → C.firstReturn B →
      0 < A.total → C.total < 0 → j < 2*s^2

end RokickiConstant.MarkedMoments.Lag.Words.Loops

