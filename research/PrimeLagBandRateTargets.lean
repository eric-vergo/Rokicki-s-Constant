/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandAnchorTargets
import research.PrimeLagBandMassTargets

/-! # Arbitrary fixed powers in the progression discrepancy and the displaced prime test -/

open Finset Filter Topology Real
namespace RokickiConstant.MarkedMoments.Lag.Band

def powerError (k : ℕ) : Prop :=
  ∃ W : ℕ → ℝ, (∀ᶠ n in atTop, ∃ E : ℕ → ℝ, (∀ m, 0 ≤ E m) ∧
      (∀ m ∈ squarefreeRange (cutoff n), primeDiscrepancy (oddPrime n) (oddPrime (2*n)) m (E m)) ∧
      ∑ m ∈ squarefreeRange (cutoff n), (divisorsCount m:ℝ)^k * E m ≤ W n) ∧
    ∀ j : ℕ, Tendsto (fun n : ℕ ↦ (log n)^j * W n / n) atTop (𝓝 0)

/-- The cutoff for at most four shifts. -/
noncomputable def depth (n : ℕ) := ⌊(n:ℝ)^((1:ℝ)/504)⌋₊

def depthLaw : Prop :=
  ∀ᶠ n : ℕ in atTop, 2 ≤ depth n ∧ (depth n ^ 42)^4 ≤ cutoff n ∧
    log n / 1008 ≤ log (depth n) ∧ log (depth n) ≤ log n

/-- Uniformity in every tuple up to the given physical width. -/
def anchorRate (k : ℕ) : Prop :=
  ∀ A j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log n)^A →
    ∀ a : Fin k → ℕ, (∀ i, a i ≤ H) → ∀ right : Bool,
      let Y := oddPrime n
      let Z := oddPrime (2*n)
      (log n)^j * |(∑ p ∈ intervalPrimes Y Z, ∏ i, clipped (depth n) Y Z (offset right p (a i))) -
        n * anchorMean (depth n) a| ≤ n

end RokickiConstant.MarkedMoments.Lag.Band
