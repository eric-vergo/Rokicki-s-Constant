/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.Height.NumberField

/-! # Weighted precision and scalar height in bits -/

open NumberField Real

namespace RokickiConstant

variable {K : Type*} [Field K] [NumberField K]

/-- Complex places have multiplicity two, real places one. -/
noncomputable def placeWeight (S : Finset (InfinitePlace K)) : ℝ :=
  (∑ v ∈ S, (v.mult : ℝ)) / Module.finrank ℚ K

/-- The absolute logarithmic Weil height, in bits. -/
noncomputable def heightBits (x : K) : ℝ :=
  Height.logHeight₁ x / (Module.finrank ℚ K * log 2)

/-- A simultaneous approximation to zero at selected archimedean places. -/
def smallAtPlaces (S : Finset (InfinitePlace K)) (Q : ℝ) (x : K) : Prop :=
  ∀ v ∈ S, v x ≤ (2 : ℝ) ^ (-Q)

/-- The archimedean cap is uniform across embeddings. The finite part uses
Mathlib's finite absolute values, already raised to the local degree. -/
def scalarSizeLE (x : K) (H : ℝ) : Prop :=
  ∃ A : ℝ, (∀ v : InfinitePlace K, log⁺ (v x) ≤ A * log 2) ∧
    A + (∑ᶠ v : FinitePlace K, log⁺ (v x)) / (Module.finrank ℚ K * log 2) ≤ H

/-- The total weighted accuracy at zero is paid for by the scalar height. -/
def scalarPrecisionLaw (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (x : K) (S : Finset (InfinitePlace K)) (Q : ℝ),
    x ≠ 0 → smallAtPlaces S Q x → placeWeight S * Q ≤ heightBits x

end RokickiConstant
