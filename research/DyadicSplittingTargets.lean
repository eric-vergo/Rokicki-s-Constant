/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.Defs

/-! # Positive dyadic power tests at prime moduli -/

open Filter
open scoped Topology

namespace RokickiConstant.DyadicNonresidue

/-- Count prime moduli strictly below the cutoff that pass a finite set of power tests. -/
noncomputable def testCount (k n : ℕ) (e : Fin n → ℕ) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range X).filter fun P ↦ P.Prime ∧ P % (2 ^ k) = 1 ∧
    (∃ a : ZMod P, a ^ (2 ^ k) = 2) ∧
    ∀ i : Fin n, ¬ P ∣ oddPrime i ∧ ∃ a : ZMod P, a ^ (2 ^ e i) = oddPrime i).card

/-- At radix eight and higher, the eligible field has degree 2^(2k−2);
a positive test of exponent 2^j on a fresh odd prime contributes a factor 2^j. -/
def positiveSplittingTarget (k : ℕ) : Prop :=
  ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, e i ≤ k) →
    Tendsto (fun X ↦ (testCount k n e X : ℝ) /
      ((Finset.range X).filter Nat.Prime).card) atTop
      (𝓝 (((2 : ℝ) ^ (2 * k - 2) * ∏ i, (2 : ℝ) ^ e i)⁻¹))

/-- The nearest dyadic extension of the checked quartic splitting theorem. -/
def octicSplittingTarget : Prop := positiveSplittingTarget 3

end RokickiConstant.DyadicNonresidue
