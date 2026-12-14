/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTwistTargets
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! # Two families of twists in the centered race -/

open Finset Real DirichletCharacter
namespace RokickiConstant.MarkedMoments

/-- The two terms in the centered prime sum have conductors ℓ and 4ℓ. -/
noncomputable def quarterTwist {ℓ : ℕ} (χ : DirichletCharacter ℂ ℓ) :
    DirichletCharacter ℂ (4 * ℓ) :=
  changeLevel (ℓ.dvd_mul_left 4) χ *
    changeLevel (Nat.dvd_mul_right 4 ℓ) (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))

/-- Prime test moduli strictly larger than the window. -/
def testPrimes (H : ℕ) : Finset ℕ := (Ioc H (2 * H)).filter Nat.Prime

abbrev ActiveCharacter (ℓ : ℕ) := {χ : DirichletCharacter ℂ ℓ // χ ≠ 1}

/-- The total unweighted character cost before the shift estimate. -/
noncomputable def quarterMass (X Z ℓ : ℕ) : ℝ :=
  letI : Fintype (ActiveCharacter ℓ) := Fintype.ofFinite _
  ∑ χ : ActiveCharacter ℓ, (‖primeTwist X Z χ.val‖ + ‖primeTwist X Z (quarterTwist χ.val)‖)

/-- Twisting realizes the actual race on all arguments, including nonunits. -/
def quarterEvaluation : Prop :=
  ∀ (ℓ p : ℕ) (χ : DirichletCharacter ℂ ℓ),
    quarterTwist χ p = χ p * (ZMod.χ₄ p : ℂ)

/-- Neither family costs a multiplicity factor. -/
def quarterFamilyLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X Z H : ℕ, 3 ≤ X → X ≤ Z → 4 ≤ Z → 2 ≤ H →
    ((8 * H : ℕ) : ℝ) ≤ sqrt Z →
    ∑ ℓ ∈ testPrimes H, quarterMass X Z ℓ ≤
      (2 * (C * primitiveScale Z (8 * H : ℕ)) +
        2 * sqrt Z * log Z * ((8 * H : ℕ) : ℝ)^2) / log X

end RokickiConstant.MarkedMoments
