/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderBridgeTargets
import Mathlib.Analysis.SumIntegralComparisons

/-! # Changing the physical weight on the original odd-prime positions -/

open Finset Filter Topology MeasureTheory
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

/-- Distance between the two actual anchor primes, measured in bit lengths of N. -/
noncomputable def distance (N m n : ℕ) : ℝ :=
  ((oddPrime n - oddPrime m : ℕ) : ℝ) / depth N

/-- The kernel is finite at zero and bounded below on every compact subinterval. -/
def admissible (w : ℝ → ℝ) : Prop :=
  AntitoneOn w (Set.Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → 0 < w t

/-- The same support filter and all pairs, now with an arbitrary physical weight. -/
noncomputable def physicalScore (w : ℝ → ℝ) (S : Set ℕ) (x : ℕ → Bit) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, ∑ m ∈ range n, w (distance N m n) *
    ∑ r ∈ Ioc 0 (depth N), (1/4:ℝ)^r *
      ∑ J ∈ (range r).powerset with J.Nonempty,
        selected S x (depth N) m (J ∆ shift J (n-m))) / N

/-- A single constant and starting index work for every radius. -/
def cumulativePairLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ B : ℕ,
    (∑ n ∈ range N, ∑ m ∈ range n,
      if distance N m n ≤ B then (1:ℝ) else 0) ≤ C*N*B

/-- Uniform tail majorant for a shifted kernel on buckets of width two. -/
def bucketLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ,
    Antitone f → (∀ i, 0 ≤ f i) → Summable f →
    (∑ n ∈ range N, ∑ m ∈ range n, f ⌊distance N m n / 2⌋₊) ≤ C*N*∑' i, f i

/-- Transfer holds even for filters which fail the universal criterion. -/
def kernelTransferLaw : Prop :=
  ∀ w : ℝ → ℝ, admissible w → IntegrableOn w (Set.Ioi 0) →
    ∀ (S : Set ℕ) (x : ℕ → Bit),
      Tendsto (physicalScore w S x) atTop (𝓝 0) ↔ Tendsto (orderScore S x) atTop (𝓝 0)

/-- Exact order classification for each fixed integrable physical kernel. -/
def kernelOrderLaw : Prop :=
  ∀ w : ℝ → ℝ, admissible w → IntegrableOn w (Set.Ioi 0) →
    ∀ S : Set ℕ, (∀ x : ℕ → Bit, Normal x ↔
      Tendsto (physicalScore w S x) atTop (𝓝 0)) ↔ meetsMultiples S

end RokickiConstant.PrimeXor
