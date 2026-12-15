/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitRawTargets
import research.DigitWeakTargets

/-! # Consequences of fixed and dyadic uncentered orders -/

namespace RokickiConstant.Angular
open Real

def rawWeakLaw : Prop :=
  ∀ m : ℕ, 2 ≤ m → rawOrder digitSeries m → angularWeakLimit

def dyadicOrders : Set ℕ := {n | ∃ k : ℕ, n = 2^k}

/-- The same set tests normality via F but fails as a universal signed test. -/
def dyadicOrderLaw : Prop :=
  (rokickiConstant.IsNormal 2 ↔ rawTests dyadicOrders digitSeries) ∧
    ¬ (∀ x : ℕ → GapWords.Bit, GapWords.Normal x ↔ vanishes dyadicOrders (signedSeries x))

end RokickiConstant.Angular
