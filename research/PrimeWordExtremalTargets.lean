/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopWalkTargets
import Mathlib.Analysis.Real.Sqrt

/-! # Sharpness of the two-return word bound in unrestricted binary streams -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

/-- Returns may contain other visits to the common word. Words are counted on both
closed intervals of starts, while the two sign sums omit their right endpoints. -/
def opposite (z : ℕ → Fin 2) (k x y u v : ℕ) : Prop :=
  x < y ∧ u < v ∧ word z k x = word z k y ∧ word z k x = word z k u ∧
    word z k u = word z k v ∧ 0 < ∑ i ∈ range (y-x), weight z (x+i) ∧
    (∑ i ∈ range (v-u), weight z (u+i)) < 0

noncomputable def visits (z : ℕ → Fin 2) (k x y u v : ℕ) :=
  ((Icc x y ∪ Icc u v).image (word z k)).card

/-- One stream and two adjacent returns suffice simultaneously at every eligible length. -/
def binaryWitnessLaw : Prop :=
  ∀ t : ℕ, 0 < t → ∃ (z : ℕ → Fin 2) (p v : ℕ),
    (∑ i ∈ range p, weight z i) = 1 ∧ (∑ i ∈ range (v-p), weight z (p+i)) = -1 ∧
    ∀ k : ℕ, 0 < k → 2*k ≤ t^2+1 →
      opposite z k 0 p p v ∧ visits z k 0 p p v ≤ k+t

def binaryMinimumLaw : Prop :=
  ∀ k : ℕ, 0 < k → IsLeast
    {d : ℕ | ∃ (z : ℕ → Fin 2) (x y u v : ℕ), opposite z k x y u v ∧
      visits z k x y u v = d} (k + ⌈Real.sqrt (2*k-1:ℝ)⌉₊)

end RokickiConstant.MarkedMoments.Lag.Words.Loops
