/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModDyadic
import research.GapJointTargets

/-! # The rational part of the difference set on a moving binary grid -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount

def aligned (a : ℕ → ℕ) : Prop :=
  Monotone a ∧ (∀ i, a (i+1) ≤ a i+1) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, log i ≤ C * binaryGrid a i

def realizes (a x : ℕ → ℕ) (u : ℝ) : Prop :=
  StrictMono x ∧ HasSum (term x) u ∧
    (∀ᶠ i : ℕ in atTop, x i ≡ primes i [MOD binaryGrid a i]) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i : ℕ in atTop, |(x i:ℝ)-primes i| ≤ A*log i

/-- The two orbits approach the same integer grid simultaneously. -/
def gridOrbitLaw : Prop :=
  fixedClusters → ∀ a, aligned a → ∀ x z u v, realizes a x u → realizes a z v →
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ l ≥ M, ∃ i j : ℤ,
      |2^l * (u-ErdosPrimeSeries.primeSeries)-i| < ε ∧
      |2^l * (v-ErdosPrimeSeries.primeSeries)-j| < ε

def rationalGridLaw : Prop :=
  fixedClusters → ∀ a, aligned a → ∀ x z u v, realizes a x u → realizes a z v →
    ∀ r : ℚ, u-v = r → dyadic (u-v)

/-- Every dyadic difference occurs, even by finite changes after an
arbitrary common prefix. The two totals need not be rational. -/
def sharpGridLaw : Prop :=
  ∀ a : ℕ → ℕ, ∀ N : ℕ, ∀ d : ℝ, dyadic d →
    ∃ x z u v, realizes a x u ∧ realizes a z v ∧ u-v = d ∧
    (∀ i ≤ N, x i = primes i ∧ z i = primes i) ∧
    (∀ᶠ i in atTop, x i = primes i ∧ z i = primes i) ∧
    ∃ j : ℕ, ∀ i, i ≠ j → x i = z i

end MovingMod

end RokickiConstant.GapModel
