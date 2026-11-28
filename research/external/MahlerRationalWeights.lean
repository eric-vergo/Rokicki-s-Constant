/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerRationalWeights
import research.external.Shiu

/-! # Native prime Mahler theorem for all nonconstant rational residue weights -/

namespace RokickiConstant.External

/-- Every nonconstant rational weight gives independent formal dilations over every
characteristic-zero field at every integer radix. -/
theorem independentNativeWeightDilates {q b : ℕ} [NeZero q] (hb : 2 ≤ b)
    (w : (ZMod q)ˣ → ℚ) (hn : ∃ u v, w u ≠ w v) (K : Type*) [Field K] [CharZero K] :
    IndependentNativeWeightDilates K b (by omega) (fun u ↦ (w u : K)) :=
  (shiuHypothesis (NeZero.pos q)).independentNativeWeightDilates hb w hn K

end RokickiConstant.External

#print axioms RokickiConstant.External.independentNativeWeightDilates
