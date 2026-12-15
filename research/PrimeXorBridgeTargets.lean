/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorTargets
import research.AveragedRace

/-! # Three ingredients of the single-limit prime XOR criterion -/

open Real Finset Filter Topology
namespace RokickiConstant.PrimeXor
open DampedRace

/-- Number of shifts and maximum length in a sample. -/
def depth (N : ℕ) : ℕ := Nat.log 2 N + 1

/-- A positive weight decreasing with the physical separation of the two primes. -/
noncomputable def weight (N m n : ℕ) : ℝ := (1/2:ℝ)^band (depth N) m n

/-- A fixed lag and length decompose into the squared averages of nonempty sign products. -/
def signExpansion : Prop :=
  ∀ L m k r : ℕ, 0 < L →
    collision L m (m+(k+1)) r - (1/2:ℝ)^r =
      (1/2:ℝ)^r * ∑ J ∈ (range r).powerset with J.Nonempty, DampedRace.score J 1 L m k ^ 2

/-- The weighted number of choices of one intervening prime is bounded per anchor. -/
def weightedRankBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop,
    (∑ k ∈ range N, ∑ m ∈ range (N-(k+1)),
      weight N m (m+(k+1)) * k) ≤ C*N

/-- Under normality, moving averages over a growing set of shifts have vanishing
second moment at every fixed positive lag. -/
def movingSquareLaw : Prop :=
  rokickiConstant.IsNormal 2 → ∀ J : Finset ℕ, J.Nonempty → ∀ k : ℕ,
    Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, DampedRace.score J 1 (depth N) m k ^ 2) / N)
      atTop (𝓝 0)

end RokickiConstant.PrimeXor
