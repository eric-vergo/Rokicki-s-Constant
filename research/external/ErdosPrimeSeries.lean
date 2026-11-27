/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErdosPrimeSeries
import research.external.CoordinateIndependence

/-! # Irrational bit truncations of the Erdős prime series

The prime-run input for every power of two is supplied by the checked bounded-span theorem.
The series with all prime bits retained is the subject of Erdős problem 251.
-/

namespace RokickiConstant.External

/-- Every truncation retaining at least two bits of each odd prime is irrational. -/
theorem irrational_erdos_bitSection {k : ℕ} (hk : 2 ≤ k) :
    Irrational (ErdosPrimeSeries.bitSection k) :=
  ErdosPrimeSeries.irrational_bitSection hk (shiuHypothesis_two_pow k hk)

#print axioms irrational_erdos_bitSection
#print axioms ErdosPrimeSeries.bitSection_two
#print axioms ErdosPrimeSeries.tendsto_bitSection
#print axioms ErdosPrimeSeries.primeSeries_eq_tsum_primeBitCoordinate

end RokickiConstant.External
