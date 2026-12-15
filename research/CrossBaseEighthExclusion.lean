/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEighthCertificate
import research.CrossBaseEighthCoverage

/-! # The first comparison of the coupled divisions cannot have period twice an odd number -/

namespace RokickiConstant.CrossBase.Eighth

/-- Both signs exclude every period with precisely one factor of two. -/
theorem Machine.exclude {neg : Bool} {x : Nat → Letter} {d : Nat → State} {t : Nat → Bool}
    (h : Machine neg x d t) {L : Nat} (hL : L % 2 = 1)
    (hp : ∀ i, (x (i + 2 * L)).r = (x i).r) : False :=
  h.no_period (starts_checked neg) (windows_checked neg) hL hp

end RokickiConstant.CrossBase.Eighth

#print axioms RokickiConstant.CrossBase.Eighth.Machine.exclude
