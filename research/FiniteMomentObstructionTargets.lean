/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MarkedMomentTargets

/-! # Finite signed weights with invisible low moments -/

namespace RokickiConstant.MarkedMoments

/-- Raw signed multiplicities of K+1 fair-bit labels of weight d. -/
def layoutWeight (K d : ℕ) : ℝ := (-1 : ℝ) ^ d * (K + 1).choose d

/-- The finite part of the common-separation model, before normalizing by
the number of labels and multiplying by the common triangular factor. -/
def finiteObstructionLaw : Prop :=
  ∀ K, layoutWeight K 0 = 1 ∧
    (∀ k ≤ K, moment (K + 2) (layoutWeight K) 1 k = 0) ∧
    moment (K + 2) (layoutWeight K) 1 (K + 1) = (-1 : ℝ) ^ (K + 1)

end RokickiConstant.MarkedMoments
