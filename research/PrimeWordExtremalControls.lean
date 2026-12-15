/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordExtremal

/-! # The smallest even and odd excess parameters -/

namespace RokickiConstant.MarkedMoments.Lag.Words.Loops.Extremal

private def exampleStream (m a : ℕ) : Stream :=
  let p := 2*m+1
  splice p (a*p+(a+1)) (run m) (prepend (a*p) (run m) (fun _ ↦ 1))

/-- At t=1 the two blocks are 0 and 1. At t=2 they are 100 and 1.
The two closed intervals are respectively [0,1],[1,4] and [0,3],[3,8]. -/
theorem small_counts :
    opposite (exampleStream 0 0) 1 0 1 1 4 ∧
    opposite (exampleStream 1 0) 2 0 3 3 8 ∧
    visits (exampleStream 0 0) 1 0 1 1 4 = 2 ∧
    visits (exampleStream 1 0) 2 0 3 3 8 = 4 := by
  unfold opposite
  decide +kernel

end RokickiConstant.MarkedMoments.Lag.Words.Loops.Extremal

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.Extremal.small_counts
