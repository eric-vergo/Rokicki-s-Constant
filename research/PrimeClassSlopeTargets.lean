/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassWeightTargets
import research.PrimeWordSlopeTargets

/-! # Centered rational binary readings in native prime order -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass
open MarkedMoments.Lag.Words.Loops

noncomputable def slopeSign (a m : ℕ) (z : ℕ → Fin 2) (i : ℕ) : ℝ :=
  (slopeWeight a m z i : ℝ) / m

def slopeLeadLaw (a m : ℕ) (z : ℕ → Fin 2) : Prop :=
  ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ i ≤ 3*n, |∑ j ∈ range i, slopeSign a m z j| ≤ K*n*exp (-c * sqrt (log n))

def slopeBudgetLaw (a m : ℕ) (z : ℕ → Fin 2) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ b B : ℝ, 0 < b ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, 0 < P → (P:ℝ) ≤ (log n)^A →
      ∀ f, weightedBudget (slopeSign a m z) n P f →
        b*n ≤ (log (n:ℝ))^B * ∑ i ∈ Ico n (2*n), f i

/-- The fraction a/m is the density of ones among the reduced classes.
No lowest-term assumption is made. -/
def slopeInputLaw (q : ℕ) [NeZero q] : Prop :=
  ∀ a m : ℕ, 0 < a → a < m → ∀ w : (ZMod q)ˣ → Fin 2,
    m * #{u | w u = 1} = a * q.totient →
      slopeLeadLaw a m (digits w) ∧ slopeBudgetLaw a m (digits w)

end RokickiConstant.PrimeClass
