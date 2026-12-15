/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlope

/-! # The half-slope specialization and a one-third equality case -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

/-- At slope one half this gives the original integral bound, with
the same orientation of the signs. -/
theorem slopeHalf : sharpBinaryLoopLaw := by
  intro z k t hk S hs x y u v hxy huv ex exu eu hx hu hp hq
  have e : slopeWeight 1 2 z = weight z := by
    funext i
    unfold slopeWeight weight valDigit
    split
    · rename_i he; rw [he]; decide
    · rename_i he; rw [show (z i).val = 0 by omega]; decide
  have h := slopeLoopLaw_proof 1 2 (by decide) (by decide) z k t hk S hs x y u v
    hxy huv ex exu eu hx hu (by rwa [e]) (by rwa [e])
  nlinarith

private def thirds (i : ℕ) : Fin 2 := if i = 3 ∨ i = 5 then 1 else 0

/-- The prefix 00010100 returns to 00 at 0,1,6, with three words and
sums +1 and −1. The complement reverses the signs at slope two thirds. -/
theorem slopeThirds :
    word thirds 2 0 = word thirds 2 1 ∧ word thirds 2 1 = word thirds 2 6 ∧
    ((Icc 0 6).image (word thirds 2)).card = 3 ∧
    slopeWeight 1 3 thirds 0 = 1 ∧
    (∑ i ∈ range 5, slopeWeight 1 3 thirds (1+i)) = -1 ∧
    slopeWeight 2 3 (fun i ↦ 1 - thirds i) 0 = -1 ∧
    (∑ i ∈ range 5, slopeWeight 2 3 (fun j ↦ 1 - thirds j) (1+i)) = 1 := by
  decide +kernel

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.slopeHalf
#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.slopeThirds
