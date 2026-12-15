/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopWalkTargets

/-! # Opposite returns around a rational binary frequency -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

/-- Positive sum means a frequency of ones strictly below `a/m`. -/
def slopeWeight (a m : ℕ) (z : ℕ → Fin 2) (i : ℕ) : ℤ :=
  (a : ℤ) - m * (z i).val

/-- Two returns to a common word may have intervening visits. Count words
on the closed intervals of starts and take weights on half-open intervals. -/
def slopeLoopLaw : Prop :=
  ∀ (a m : ℕ), 0 < a → a < m →
    ∀ (z : ℕ → Fin 2) (k t : ℕ), 0 < k → ∀ S : Finset (Block k), S.card ≤ k+t →
    ∀ x y u v : ℕ, x < y → u < v →
      word z k x = word z k y → word z k x = word z k u → word z k u = word z k v →
      (∀ i ∈ Icc x y, word z k i ∈ S) → (∀ i ∈ Icc u v, word z k i ∈ S) →
      0 < ∑ i ∈ range (y-x), slopeWeight a m z (x+i) →
      (∑ i ∈ range (v-u), slopeWeight a m z (u+i)) < 0 → 4*(k+t) ≤ m*(t+1)^2

/-- A common prefix bounds the determinant of the period lengths and sums.
The vanishing bound for `s = 0` rules out complete overlap at every slope. -/
def periodDeterminantLaw : Prop :=
  ∀ (f g : ℕ → ℤ) (P Q s m : ℕ), 0 < P → 0 < Q →
    Function.Periodic f P → Function.Periodic g Q →
    (∀ i, f i - g i ≤ m) → (∀ i, i+s+1 < P+Q → f i = g i) →
    let a := s/2
    let b := s-a
    2*((Q:ℤ)*(∑ i ∈ range P, f i) - (P:ℤ)*(∑ i ∈ range Q, g i)) ≤
      (m:ℤ)*((a:ℤ)*(a+1)+(b:ℤ)*(b+1))

end RokickiConstant.MarkedMoments.Lag.Words.Loops
