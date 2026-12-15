/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagWindow
import research.PrimeTripleTargets

/-! # Higher local moments and near-quadratic equal-pair bounds -/

open Finset Filter Real
namespace RokickiConstant
namespace PrimeTupleSelberg

/-- Every fixed positive integral moment of the shift loss is bounded on average. -/
def lossMoments : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ,
    ∑ d ∈ Ioc 0 H, tripleLoss d ^ k ≤ C * H

end PrimeTupleSelberg

namespace MarkedMoments
open Lag

/-- A factorial moment of all forward primes within physical distance H. -/
def forwardMoments : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ H : ℕ,
    (∑ i ∈ Ico n (2*n), ((ahead i H).choose k : ℝ)) * (log n)^k ≤ C * n * H^k

/-- The raw moment of the window counts at the lag-dependent width. -/
def windowMoments : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d →
    let H := lagWidth n d
    ∑ x ∈ range (oddPrime (2*n) + H), ((window n H x).card : ℝ)^(k+1) ≤
      C * H * n * (d:ℝ)^(2*k)

/-- One constant depending on ε covers every fixed logarithmic power of the lag. -/
def primeLagPowerLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A →
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
    ∀ a : ℕ, a ≤ 1 → c * n ≤ (d:ℝ)^(2+ε) * lagCount n d a

end MarkedMoments
end RokickiConstant
