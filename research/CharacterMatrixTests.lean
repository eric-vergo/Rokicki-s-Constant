/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterMatrixTargets
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # Tests for the one-cut identity approximation and character orbits -/

open scoped Matrix.Norms.Frobenius

namespace RokickiConstant

variable {I K : Type*} [Field K] [CharZero K] [Fintype I]

/-- If the target is identity at one embedding, every singular approximation at the
other must pay the complementary error, measured in the Frobenius norm. -/
def identitySeparation [DecidableEq I] (A B : Matrix I I ℂ) : Prop :=
  ∀ C : Matrix I I ℂ, C.rank < Fintype.card I → 1 ≤ ‖1 - A‖ + ‖B - C‖

/-- The unit rows and primitive-power columns of a character. -/
noncomputable def characterPowerMatrix {q : ℕ} (h : ℕ) [NeZero h] (ι : K →ₐ[ℚ] ℂ)
    (ψ : DirichletCharacter K q) : Matrix (ZMod q)ˣ (ZMod h)ˣ ℂ :=
  Matrix.of fun u t ↦ ι (ψ u) ^ (t : ZMod h).val

/-- The coefficient matrix of the four power-basis traces for a fifth root. -/
noncomputable def fifthTraceMatrix (ι : K →ₐ[ℚ] ℂ) (ζ : K) : Matrix (Fin 4) (ZMod 5)ˣ ℂ :=
  Matrix.of fun i t ↦ ι ζ ^ ((t : ZMod 5).val * (i : ℕ))

end RokickiConstant
