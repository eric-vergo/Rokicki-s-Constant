/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagCycle
import research.PrimeLagCycleSharp

/-! # Explicit thresholds for equal pairs of actual odd-prime digits -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

theorem double_shell : doubleLaw lagCount := double_of_weighted weightedShell

theorem double_prefix : doubleLaw prefixCount := double_of_weighted weightedPrefix

theorem fifth_shell : fifthLaw lagCount := fifth_of_weighted weightedShell

theorem fifth_prefix : fifthLaw prefixCount := fifth_of_weighted weightedPrefix

#print controlsLaw
#print periodicBound
#print small
#print doubleLaw
#print fifthLaw

end RokickiConstant.MarkedMoments.Lag.Cycle
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.double_shell
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.double_prefix
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.fifth_shell
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.fifth_prefix
