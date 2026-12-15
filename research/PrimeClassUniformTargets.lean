/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassWeightTargets

/-! # Simultaneous lead bounds for adaptive centered letter weights -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass

/-- A weight may be chosen after the rank, subject to the same unit bound. -/
def uniformLeadLaw (q : ℕ) [NeZero q] : Prop :=
  ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ w : (ZMod q)ˣ → ℝ, (∀ u, |w u| ≤ 1) → (∑ u, w u) = 0 →
    ∀ i ≤ 3*n, |∑ j ∈ range i, w (coprimePrimeUnit q j)| ≤
      K*n*exp (-c * sqrt (log n))

end RokickiConstant.PrimeClass
