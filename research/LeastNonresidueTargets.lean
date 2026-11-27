/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstantPNT.DigitDensity
import RokickiConstant.General.BitCoordinates
import RokickiConstant.General.LeastNonresidue
import Mathlib.Data.ZMod.QuotientRing

/-! # Target statements for the distribution of the least quadratic nonresidue

The prime ranks in `atomLaw` start at zero, so the weight of rank `t` is `2⁻⁽ᵗ⁺¹⁾`.
These propositions specify what the density proofs must establish. -/

open Filter Finset
open scoped Topology

namespace RokickiConstant.LeastNonresidueTargets

/-- For the odd prime moduli occurring in the counts, the least positive quadratic nonresidue. -/
noncomputable abbrev leastNonresidue := RokickiConstant.leastNonresidue

/-- Odd prime moduli below the strict cutoff for which the least nonresidue satisfies P. -/
noncomputable def count (P : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact ((range X).filter fun p ↦ p.Prime ∧ 2 < p ∧ P (leastNonresidue p)).card

def primeAndLeast : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → (leastNonresidue p).Prime ∧
    ¬ IsSquare ((leastNonresidue p : ℕ) : ZMod p) ∧
    ∀ a : ℕ, 0 < a → a < leastNonresidue p → IsSquare (a : ZMod p)

/-- The actual least-nonresidue construction satisfies the staged primality and minimality target. -/
theorem primeAndLeast_proof : primeAndLeast := by
  intro p hp hp₂
  let : Fact p.Prime := ⟨hp⟩
  have h : p ≠ 2 := by omega
  exact ⟨prime_leastNonresidue h, not_isSquare_leastNonresidue h,
    fun _ ha hlt ↦ isSquare_of_lt_leastNonresidue ha hlt⟩

def atomLaw : Prop := ∀ t : ℕ,
  Tendsto (fun X ↦ (count (· = Nat.nth Nat.Prime t) X : ℝ) / count (fun _ ↦ True) X)
    atTop (𝓝 ((1 / 2 : ℝ) ^ (t + 1)))

def conditionalLaw (A : ℕ → Prop) [DecidablePred A] : Prop :=
  Tendsto (fun X ↦ (count (fun r ↦ 2 < r ∧ A r) X : ℝ) / count (2 < ·) X) atTop
    (𝓝 (∑' n : ℕ, (if A (oddPrime n) then 1 else 0 : ℝ) / 2 ^ (n + 1)))

def originalDensity : Prop :=
  Tendsto (fun X ↦ (count (fun r ↦ r % 4 = 3) X : ℝ) / count (2 < ·) X)
    atTop (𝓝 Real.rokickiConstant)

def bitDensity : Prop := ∀ j : ℕ,
  Tendsto (fun X ↦ (count (fun r ↦ 2 < r ∧ r.testBit j) X : ℝ) / count (2 < ·) X)
    atTop (𝓝 (Real.primeBitCoordinate j))

/-- Conditioning on survival past N odd primes gives the actual normalized binary tail. -/
def tailDensity : Prop := ∀ N : ℕ,
  let cutoff := if N = 0 then 2 else oddPrime (N - 1)
  Tendsto (fun X ↦ (count (fun r ↦ cutoff < r ∧ r % 4 = 3) X : ℝ) / count (cutoff < ·) X)
    atTop (𝓝 (binaryTail Real.rokickiDigit N))

end RokickiConstant.LeastNonresidueTargets
