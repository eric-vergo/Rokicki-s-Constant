/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandTargets

/-! # A common prime band for any finite number of slots -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High

noncomputable def coeffCost (k : ℕ) : ℝ := 2 + 2^k * (2^k * 2)
noncomputable def slotCost (k : ℕ) : ℝ := 2^k * (2 * coeffCost k)

/-- Intersecting test slots use one common prime band. -/
noncomputable def unitMean {k m : ℕ} (B : Finset ℕ) (L : ℕ) (σ : Fin k → Fin m)
    (a : Fin m → ℕ) : ℝ :=
  let P := ∏ p ∈ B, p
  let U := (range P).filter fun u ↦ Nat.Coprime u P
  (∑ u ∈ U, ∏ i, truncated B L (u + a (σ i))) / U.card

/-- For a prime in the band, record exactly which of the divisors it divides. -/
abbrev Slots (k : ℕ) := Finset (Fin k)

/-- A divisor may use at most L primes. The divisors share a prime band. -/
def retained (k : ℕ) (B : Finset ℕ) (L : ℕ) :=
  (univ : Finset (↥B → Slots k)).filter fun t ↦ ∀ i : Fin k, #{p | i ∈ t p} ≤ L

/-- A uniform error estimate for the generic coefficient.
The hypothesis bounds each local sum with weight 2 on every nonempty slot set. -/
def capSlotsLaw (k : ℕ) : Prop :=
  ∀ B : Finset ℕ, ∀ L : ℕ, ∀ f : ↥B → Slots k → ℝ, ∀ u : ↥B → ℝ,
    (∀ p, ∑ s, (if s = ∅ then 1 else 2:ℝ) * |f p s| ≤ 1 + u p) →
    |(∑ t ∈ retained k B L, ∏ p, f p (t p)) - ∏ p, ∑ s, f p s| ≤
      exp (∑ p, u p) / 2^L

/-- Local expectation when a prime occurs only in the slots of I. -/
noncomputable def slotMean {k m : ℕ} (p : ℕ) (σ : Fin k → Fin m) (a : Fin m → ℕ)
    (I : Slots k) : ℝ :=
  (∑ u ∈ Ico 1 p, ∏ i ∈ I, localTerm p (u + a (σ i))) / (p-1:ℝ)

/-- The generic coefficient is normalized in the empty slot.
All others cost a reciprocal prime, including generic coefficients in nonempty slots. -/
def slotLaw (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m : ℕ, ∀ σ : Fin k → Fin m, Function.Surjective σ →
    ∃ f : Slots k → Label m → ℝ,
      (∀ I a, slotMean p σ a I = ∑ e, f I e * hit p a e) ∧
      f ∅ none = 1 ∧
      (∀ I e, I ≠ ∅ ∨ e ≠ none → |f I e| ≤ coeffCost k/(p:ℝ)) ∧
      ∑ I, f I none = ((p:ℝ)/(p-1))^k * (1-(m:ℝ)/(p-1))

def bandSlotsLaw (k : ℕ) : Prop :=
  ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) → ∀ L m : ℕ, ∀ σ : Fin k → Fin m, ∀ a : Fin m → ℕ,
    unitMean B L σ a = ∑ t ∈ retained k B L, ∏ p : ↥B, slotMean p.val σ a (t p)

/-- Coefficients independent of the shifts. On each exceptional prime pay O(1/p).
In the absence of any exception, the omitted terms cost O(2^(-L)) uniformly in L. -/
def bandExpansionLaw (k : ℕ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
    ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) → (∑ p ∈ B, 1/(p:ℝ)) ≤ D →
    ∀ L m : ℕ, ∀ σ : Fin k → Fin m, Function.Surjective σ →
    ∃ c : (↥B → Label m) → ℝ,
      (∀ a : Fin m → ℕ, unitMean B L σ a =
        ∑ e, c e * ∏ p : ↥B, hit p.val a (e p)) ∧
      (∀ e, |c e| ≤ K * ∏ p : ↥B, if (e p).isSome then K/(p.val:ℝ) else 1) ∧
      |c (fun _ ↦ none) - ∏ p ∈ B, ((p:ℝ)/(p-1))^k * (1-(m:ℝ)/(p-1))| ≤ K / 2^L

end RokickiConstant.MarkedMoments.Lag.Band.High
