/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSixTargets

/-! # A balanced seven-edge control for the four-letter problem -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

namespace Flow

/-- The periodic reading 11011000. -/
def bit (i : ℕ) : ℕ := if i % 8 ∈ ({0,1,3,4} : Finset ℕ) then 1 else 0

def pair (d i : ℕ) := (bit i, bit (i+d))

def three (i : ℕ) := (bit i,bit (i+1),bit (i+2))

def four (i : ℕ) := (bit i,bit (i+1),bit (i+2),bit (i+3))

/-- Balance and full pair support at lags one through seven do not force
eight four-letter words. At the period itself only equal pairs occur. -/
theorem cyclic_control :
    (∑ i ∈ range 8, bit i) = 4 ∧
      ((range 8).image three).card = 6 ∧ ((range 8).image four).card = 7 ∧
      (∀ d ∈ Icc 1 7, ((range 8).image (pair d)).card = 4) ∧
      ((range 8).image (pair 8)).card = 2 := by
  decide

end Flow

end RokickiConstant.MarkedMoments.Lag.Words

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Flow.cyclic_control
