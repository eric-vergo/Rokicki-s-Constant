/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeMomentTargets

/-! # Sparse lengths and a common window across words -/

open Real Finset

namespace RokickiConstant.MarkedMoments

open GapWords

/-- Take arbitrarily large word lengths r+2 with a common fixed multiple
B of the logarithmic window, such that B/(r+1) is also arbitrarily large. -/
def sparsePrimeMomentLaw : Prop :=
  (∀ M : ℕ, ∃ r B : ℕ, M ≤ r ∧ M * (r + 1) ≤ B ∧
    ∀ w : Word (r + 2), balancedSelections w B ∧ geometricEnvelope w B) →
      rokickiConstant.IsNormal 2

end RokickiConstant.MarkedMoments
