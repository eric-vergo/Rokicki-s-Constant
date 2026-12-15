/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridSharp

/-! # Growing divisors chosen independently at every index -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount
open MeasureTheory ErdosPrimeSeries

/-- Each sequence can use its own constant and qualifying dyadic
divisors. No relation between successive choices is required. -/
def flexible (x : ℕ → ℕ) (u : ℝ) : Prop :=
  StrictMono x ∧ HasSum (term x) u ∧
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ i : ℕ in atTop, |(x i:ℝ)-primes i| ≤ A*log i) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∃ e : ℕ,
      log i ≤ C * (2:ℝ)^e ∧ x i ≡ primes i [MOD 2^e]

def family : Set ℝ := {u | ∃ x, flexible x u}

/-- A single null set, with simultaneous returns and the exact rational
difference classification even for members using different moduli. -/
def familyLaw : Prop :=
  fixedClusters →
    volume family = 0 ∧
    (∀ u ∈ family, ∀ v ∈ family, ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ l ≥ M, ∃ i j : ℤ,
      |2^l*(u-primeSeries)-i| < ε ∧ |2^l*(v-primeSeries)-j| < ε) ∧
    ∀ r : ℚ, (∃ u ∈ family, ∃ v ∈ family, u-v = r) ↔ dyadic (r:ℝ)

end MovingMod

end RokickiConstant.GapModel
