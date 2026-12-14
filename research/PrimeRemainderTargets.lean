/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCompletionTargets
import research.QuarterFamilyTargets

/-! # Character contribution to the centered mixed product -/

open Finset Real
open scoped ComplexConjugate
namespace RokickiConstant.MarkedMoments

/-- Exact centered prime weight times the character, on a common half-open interval. -/
noncomputable def centeredTwist (X Z : ℕ) (m : ℝ) {ℓ : ℕ} (χ : DirichletCharacter ℂ ℓ) : ℂ :=
  ∑ p ∈ Ico X Z with p.Prime, (1 - (m : ℂ) * (ZMod.χ₄ p : ℂ)) * χ p

/-- Character part of the mixed product from one test modulus, with the sign removed. -/
noncomputable def modulusRemainder (X Z H ℓ : ℕ) (m : ℝ) : ℂ :=
  letI : Fintype (ActiveCharacter ℓ) := Fintype.ofFinite _
  (ℓ : ℂ) / (ℓ - 1 : ℂ)^2 * ∑ χ : ActiveCharacter ℓ, centeredTwist X Z m χ.val *
    conj ((characterWindow χ.val H Complex.I + characterWindow χ.val H (-Complex.I)) / 2)

/-- Uniform bound before any asymptotic specialization of the width. -/
def primeRemainderLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X Z H : ℕ, ∀ m : ℝ, 3 ≤ X → X ≤ Z → 4 ≤ Z → 2 ≤ H →
    ((8 * H : ℕ) : ℝ) ≤ sqrt Z → |m| ≤ 1 →
    ‖∑ ℓ ∈ testPrimes H, modulusRemainder X Z H ℓ m‖ ≤
      2 * sqrt (2 * H) * ((2 * (C * primitiveScale Z (8 * H : ℕ)) +
        2 * sqrt Z * log Z * ((8 * H : ℕ) : ℝ)^2) / log X)

end RokickiConstant.MarkedMoments
