/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandRate
import research.external.PrimeLag

/-! # Unconditional rates for actual odd prime anchors -/

namespace RokickiConstant.MarkedMoments.Lag.Band

theorem powerError_proof (k : ℕ) : powerError k := powerError_of_progressions lagProgressions_proof k

theorem anchorRate_proof (k : ℕ) (hk : k ≤ 4) : anchorRate k :=
  anchorRate_of_error hk (powerError_proof k)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.powerError_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Band.anchorRate_proof
