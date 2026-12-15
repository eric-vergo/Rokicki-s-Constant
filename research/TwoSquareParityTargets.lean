/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import RokickiConstant.General.TwoSquares

/-! # Parity of the increasing sequence of positive sums of two squares -/

open Finset Function
namespace RokickiConstant.TwoSquare

/-- No bounded error around a linear trend for the actual odd-count sequence. -/
def parityDiscrepancyLaw : Prop :=
  ∀ c C : ℝ, ∃ K : ℕ, C < |(∑ k ∈ range K, ((Nat.sumTwoSq k % 2 : ℕ) : ℝ)) - c*K|

def parityAperiodicLaw : Prop :=
  ∀ P : ℕ, 0 < P → ¬ EventuallyPeriodic (fun k ↦ Nat.sumTwoSq k % 2) P

def parityIrrationalLaw : Prop :=
  ∀ b : ℕ, 2 ≤ b → Irrational (Real.sumTwoSqParityConstant b)

end RokickiConstant.TwoSquare
