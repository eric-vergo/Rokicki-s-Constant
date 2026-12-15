/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandTargets

/-! # The loss from simultaneous truncations of four intersecting divisor sums -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- For a prime in the band, record exactly which of the four divisors it divides. -/
abbrev Slots := Finset (Fin 4)

/-- A divisor may use at most L primes. The four divisions share a prime band. -/
def retained (B : Finset ℕ) (L : ℕ) :=
  (univ : Finset (↥B → Slots)).filter fun t ↦ ∀ i : Fin 4, #{p | i ∈ t p} ≤ L

/-- A uniform error estimate for the generic coefficient.
The hypothesis bounds each local sum with weight 2 on every nonempty slot set. -/
def capSlotsLaw : Prop :=
  ∀ B : Finset ℕ, ∀ L : ℕ, ∀ f : ↥B → Slots → ℝ, ∀ u : ↥B → ℝ,
    (∀ p, ∑ s, (if s = ∅ then 1 else 2:ℝ) * |f p s| ≤ 1 + u p) →
    |(∑ t ∈ retained B L, ∏ p, f p (t p)) - ∏ p, ∑ s, f p s| ≤
      exp (∑ p, u p) / 2^L

end RokickiConstant.MarkedMoments.Lag.Band
