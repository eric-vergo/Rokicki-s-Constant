/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLag
import research.external.PrimeLagBV

/-! # Equal digit pairs of Rokicki’s constant at growing rank lags -/

open Filter Real
namespace RokickiConstant.MarkedMoments
open GapCarry PrimeTupleSelberg

theorem lagProgressions_proof : lagProgressions := by
  apply Lag.progressions_of_height
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  filter_upwards [prime_at_triple, eventually_gt_atTop 0] with n hp hn
  have h : oddPrime (2*n) ≤ allPrime (3*n) := hm.monotone (by omega : 2*n+1 ≤ 3*n)
  exact (Nat.cast_le.mpr h).trans hp

theorem uniformShellLaw_proof : uniformShellLaw := Lag.uniform_of_progressions lagProgressions_proof

theorem primeLagLaw_proof : primeLagLaw := Lag.primeLag_of_progressions lagProgressions_proof

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.lagProgressions_proof
#print axioms RokickiConstant.MarkedMoments.uniformShellLaw_proof
#print axioms RokickiConstant.MarkedMoments.primeLagLaw_proof
