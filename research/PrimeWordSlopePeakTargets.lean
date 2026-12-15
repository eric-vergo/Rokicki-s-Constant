/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordExtremalTargets
import research.PrimeWordSlopeFloorTargets

/-! # Exact list threshold at reciprocal frequencies -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

/-- The two closed walks have a common endpoint word. Each sign is
computed on the half-open interval, allowing intermediate visits. -/
def slopeOpposite (a m : ℕ) (z : ℕ → Fin 2) (k x y u v : ℕ) : Prop :=
  x < y ∧ u < v ∧ word z k x = word z k y ∧ word z k x = word z k u ∧
    word z k u = word z k v ∧ 0 < ∑ i ∈ range (y-x), slopeWeight a m z (x+i) ∧
    (∑ i ∈ range (v-u), slopeWeight a m z (u+i)) < 0

def slopeFeasible (a m k t : ℕ) : Prop :=
  ∃ (z : ℕ → Fin 2) (x y u v : ℕ),
    slopeOpposite a m z k x y u v ∧ visits z k x y u v ≤ k+t

/-- Two blocks of respective centered sums −1 and +1 suffice. The same
stream realizes every eligible length, with a choice of repeat count. -/
def slopePeakLaw : Prop :=
  ∀ a m b r P n : ℕ, 0 < a → a < m → 0 < b → 0 < r → b ≤ P →
    a*P+1 = m*b → 2 ≤ n →
    let Q := (a*r-1)*P+r
    let v := 2*Q+n*P
    let t := b+r-1
    ∃ z : ℕ → Fin 2, (∑ i ∈ range Q, slopeWeight a m z i) = 1 ∧
      (∑ i ∈ range (v-Q), slopeWeight a m z (Q+i)) = 1-(n:ℤ) ∧
      ∀ k : ℕ, 0 < k → k+t ≤ m*b*r →
        slopeOpposite a m z k 0 Q Q v ∧ visits z k 0 Q Q v ≤ k+t

/-- Exact threshold for reciprocal slopes and their complements in arbitrary
binary streams. There is no assumption about counts on actual prime streams. -/
def reciprocalCapacityLaw : Prop :=
  ∀ a m k t : ℕ, 2 ≤ m → (a = 1 ∨ a+1 = m) → 0 < k →
    (slopeFeasible a m k t ↔ k+t ≤ m*cornerCount t)

end RokickiConstant.MarkedMoments.Lag.Words.Loops
