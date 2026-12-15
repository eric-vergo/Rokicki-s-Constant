/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseFareyInput

/-! # Integer certificates for both signed prime enclosures -/

namespace RokickiConstant.CrossBase.Farey

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
/-- Two Farey brackets and a fixed-denominator gap, for each sign. -/
theorem certificates (plus : Bool) :
    let C := center 6144 Height.primePrefix12288 plus
    bracket C (2 ^ 12288) (2 ^ 6140) ∧ bracket C (2 ^ 256) (2 ^ 120) ∧ gap C (2 ^ 8) 15 := by
  cases plus <;> decide +kernel

end RokickiConstant.CrossBase.Farey

#print axioms RokickiConstant.CrossBase.Farey.certificates
