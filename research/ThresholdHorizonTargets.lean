/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.UniformThresholdDecoding
import Mathlib.NumberTheory.Primorial

/-! # The horizon for exact recovery of consecutive prime-count markers -/

namespace RokickiConstant.ErdosPrimeSeries

/-- The least zero-based marker index at which exact prefix decoding fails.
It counts the successful initial markers. -/
noncomputable def decodingHorizon (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ j, ¬ decodesThrough k j then Nat.find h else 0

/-- All earlier prefixes decode and the very next prefix fails. -/
def exactDecodingHorizon (k t : ℕ) : Prop :=
  (∀ j < t, decodesThrough k j) ∧ ¬ decodesThrough k t

end RokickiConstant.ErdosPrimeSeries
