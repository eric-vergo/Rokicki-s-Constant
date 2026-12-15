/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandAnchorTargets

/-! # Single progression cost for any number of divisibility conditions -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- Restricting a uniform unit class to a divisor preserves its distribution. -/
def restrictMeanLaw : Prop :=
  ∀ B : Finset ℕ, (∀ p ∈ B, Nat.Prime p) → ∀ m : ℕ, m ∣ period B →
    ∀ f : ℕ → ℝ, (∀ i j, i ≡ j [MOD m] → f i = f j) →
    average true (period B) f = average true m f

def commonModulus {k : ℕ} (d : Fin k → ℕ) := univ.lcm d

noncomputable def pulseMean {k : ℕ} (P : ℕ) (a d : Fin k → ℕ) :=
  average true P (fun u ↦ if ∀ i, d i ∣ u+a i then 1 else 0)

def pulseCount {k : ℕ} (Y Z : ℕ) (right : Bool) (a d : Fin k → ℕ) :=
  #{p ∈ intervalPrimes Y Z | ∀ i, offset right p (a i) ∈ Ico Y Z ∧ d i ∣ offset right p (a i)}

/-- Cost one progression discrepancy and at most two boundary strips. -/
def pulseComparison : Prop :=
  ∀ B : Finset ℕ, (∀ p ∈ B, Nat.Prime p) → ∀ k H Y Z : ℕ, H ≤ Y →
    ∀ a d : Fin k → ℕ, (∀ i, a i ≤ H) → commonModulus d ∣ period B →
    commonModulus d < Y → ∀ E : ℝ, 0 ≤ E → primeDiscrepancy Y Z (commonModulus d) E →
    ∀ right : Bool,
      |(pulseCount Y Z right a d : ℝ) -
        (intervalPrimes Y Z).card * pulseMean (period B) a d| ≤ E + 2 * H

end RokickiConstant.MarkedMoments.Lag.Band
