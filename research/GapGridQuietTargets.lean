/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridUnion

/-! # A finite rational correction test for one-sided changes -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount
open ErdosPrimeSeries

def quiet (x : ℕ → ℕ) : Prop :=
  ∀ L N : ℕ, ∃ n ≥ N, ∀ i, n ≤ i → i < n+L → x i = primes i

def raised (x : ℕ → ℕ) : Prop :=
  (∀ᶠ i in atTop, primes i ≤ x i) ∧ (∃ᶠ i in atTop, primes i < x i)

/-- A rational correction cannot have an arbitrarily long unchanged
window compared with its local tail budget and prefix divisibility. -/
def finiteQuietLaw : Prop :=
  ∀ x : ℕ → ℕ, ∀ u : ℝ, HasSum (term x) u → ∀ r : ℚ, u-primeSeries = r →
    ∀ A : ℝ, 0 < A → ∀ n L q : ℕ, 0 < n → q ∣ 2^n → code n x ≡ code n primes [MOD q] →
    (∀ i ≥ n, primes i ≤ x i ∧ |(x i:ℝ)-primes i| ≤ A*log i) →
    (∃ᶠ i in atTop, primes i < x i) → (∀ i, n ≤ i → i < n+L → x i = primes i) →
    (q:ℝ)*2^L ≤ r.den*A*(log ((n+L:ℕ):ℝ)+1)

def thin (x : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, (edits x primes n:ℝ) ≤ ε*n

/-- The witness assumptions include infinitely many positive changes.
There is no fixed-cluster hypothesis. -/
def quietLaw : Prop :=
  (∀ x u, flexible x u → raised x → quiet x → Irrational (u-primeSeries)) ∧
    ((∃ (x : ℕ → ℕ) (r : ℚ), flexible x r ∧ raised x ∧ thin x) → Irrational primeSeries)

end MovingMod

end RokickiConstant.GapModel
