/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlopeTargets

/-! # Equality at unit excess for reciprocal integer slopes -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

/-- At slope `1/(k+1)`, two adjacent returns to the zero word can use
exactly `k+1` words, attaining the bound when `t=1`. -/
def reciprocalWitnessLaw : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (z : ℕ → Fin 2) (v : ℕ), 1 < v ∧
    word z k 0 = 0 ∧ word z k 1 = 0 ∧ word z k v = 0 ∧
    slopeWeight 1 (k+1) z 0 = 1 ∧
    (∑ i ∈ range (v-1), slopeWeight 1 (k+1) z (1+i)) = -(k:ℤ) ∧
    ((Icc 0 v).image (word z k)).card = k+1

end RokickiConstant.MarkedMoments.Lag.Words.Loops
