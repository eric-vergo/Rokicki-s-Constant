/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LocalRaceTargets

/-! # A single modified Bombieri–Vinogradov estimate at prime heights -/

open Filter Real Topology
namespace RokickiConstant.Stammer

open MarkedMoments

/-- Modulus cutoff with a fixed margin below exponent one third. -/
noncomputable def raceCutoff (x : ℕ) : ℕ := ⌈exp (log x / 4)⌉₊

/-- Real width before rounding. -/
noncomputable def raceWidth (b : ℝ) (x : ℕ) : ℝ := exp (b * sqrt (log x))

/-- Only unweighted reduced-class prime discrepancies on [x,2x) are needed,
only at x = p_n. The factor 8 is absorbed by the existential choice of b. -/
def heightProgressions (b : ℝ) (B : ℕ → ℕ) : Prop :=
  0 < b ∧ Tendsto (fun n ↦ ((B n : ℝ) - 1)⁻¹) atTop (𝓝 0) ∧
  ∀ᶠ n in atTop, let x := oddPrime n
    (B n = 1 ∨ Nat.Prime (B n)) ∧
    primeMeanError (raceCutoff x) (B n) x (2*x) (x / (raceWidth b x)^8)

/-- Endpoint condition in the exact form of the prime-counting adapter. -/
def heightDeficit : Prop :=
  Tendsto (fun x : ℕ ↦ 2 * (x.primeCounting : ℝ) - (2*x).primeCounting) atTop atTop

/-- The quarter exponent is used for denominator growth only. -/
def heightRaceLaw : Prop :=
  heightDeficit → ∀ b B, heightProgressions b B →
    raceLogInput (fun n ↦ ⌈raceWidth b (oddPrime n)⌉₊) (fun n ↦ raceCutoff (oddPrime n))
      B oddPrime (fun n ↦ 2 * oddPrime n)
      (fun n ↦ oddPrime n / (raceWidth b (oddPrime n))^8) (1/4) ∧
    unbalancedGridEscape ∧ shellExcursion ∧ allDenominatorLaw ∧ allConvergentLaw

end RokickiConstant.Stammer
