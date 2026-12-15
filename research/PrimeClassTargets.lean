/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeBinaryTargets
import RokickiConstant.General.ResidueRuns

/-! # Balanced partitions of the prime classes coprime to a fixed modulus -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass
open MarkedMoments.Lag.Binary

variable {q : ℕ} [NeZero q]

/-- Sample reduced classes in increasing prime order, starting at zero. -/
noncomputable def digits (w : (ZMod q)ˣ → Fin 2) (i : ℕ) : Fin 2 :=
  w (coprimePrimeUnit q i)

/-- Zero and one each occupy half the reduced classes. -/
def balanced (w : (ZMod q)ˣ → Fin 2) : Prop :=
  (∑ u, if w u = 1 then (-1 : ℝ) else 1) = 0

/-- The discrepancy estimate for arbitrary centered real weights. -/
def weightedLeadLaw (q : ℕ) [NeZero q] : Prop :=
  ∀ w : (ZMod q)ˣ → ℝ, (∑ u, w u) = 0 →
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ i ≤ 3*n, |∑ j ∈ range i, w (coprimePrimeUnit q j)| ≤
        K*n*exp (-c * sqrt (log n))

/-- The budget controls every binary partition, including constant ones. -/
def inputLaw (q : ℕ) [NeZero q] : Prop :=
  ∀ w : (ZMod q)ˣ → Fin 2, (balanced w → leadLaw (digits w)) ∧ budgetLaw (digits w)

end RokickiConstant.PrimeClass
