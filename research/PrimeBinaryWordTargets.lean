/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeBinaryTargets
import research.PrimeWordLoopWalkTargets
import Mathlib.Data.Fintype.Pi

/-! # Frequent binary words inside a dyadic shell -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Binary
open Words.Loops

variable (z : ℕ → Fin 2)

def starts (n k : ℕ) := Ico n (2*n+1-k)

noncomputable def copies (n k : ℕ) (w : Block k) : ℕ :=
  #{i ∈ starts n k | word z k i = w}

noncomputable def omitted (n k : ℕ) (S : Finset (Block k)) :=
  (starts n k).filter fun i ↦ word z k i ∉ S

noncomputable def frequent (n k : ℕ) (T : ℝ) :=
  univ.filter fun w : Block k ↦ T ≤ (copies z n k w : ℝ)

/-- One threshold for all polylogarithmic lists and the near-logarithmic
range of lengths. Occurrences may overlap but must fit in the shell. -/
def wordLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ k t : ℕ, t^2+1 < 2*k → (k:ℝ) ≤ (log n)^A →
        ∀ S : Finset (Block k), S.card ≤ k+t →
          exp (c * sqrt (log n)) ≤ ((omitted z n k S).card:ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k →
      (2:ℝ)^k ≤ n / exp (c * sqrt (log n))^2 →
        k + ⌈sqrt (2*k-1:ℝ)⌉₊ ≤ (frequent z n k (exp (c * sqrt (log n)))).card)

/-- A binary stream with small prefix sums and expensive local discrepancy
has many words of large multiplicity. -/
def transferLaw := ∀ z : ℕ → Fin 2, leadLaw z → budgetLaw z → wordLaw z

end RokickiConstant.MarkedMoments.Lag.Binary
