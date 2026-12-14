/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.FortyTwoRanks
import research.external.FortyTwoSigns

/-! # The actual least nonsquare on 42nd-power eligible primes -/

namespace RokickiConstant.FortyTwoNonresidue

/-- Every least nonsquare has the rank mass obtained by omitting the repeated sign. -/
theorem least_rank_density (t : ℕ) :
    RelativePrimeDensity.HasDensity eligible
      (fun P ↦ Erdos980.leastKthPowerNonresidue 2 P = oddPrime t) (rankMass t) :=
  least_density independentSquareLaw_proof t

/-- The least nonsquare has class-three density twice Rokicki’s constant minus three quarters. -/
theorem leastSquareLaw_proof : leastSquareLaw :=
  leastSquareLaw_of_independent independentSquareLaw_proof

end RokickiConstant.FortyTwoNonresidue
