/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapPair

/-! # A short forecast using many visits to the same residue -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- Each visit points to another (possibly itself) with the same signature.
At most K visits may point to any one target. -/
def forecast (N L K : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Ico N (2*N), f i ∈ Ico N (2*N)) ∧
  (∀ i ∈ Ico N (2*N), signature i L = signature (f i) L) ∧
  ∀ j ∈ Ico N (2*N), ((Ico N (2*N)).filter (f · = j)).card ≤ K

/-- Capped sum of forward k-gap packets. At k = 1 only half the next gap is used. -/
noncomputable def forecastScore (N L k : ℕ) (c : ℝ) (f : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Ico N (2*N), min ((blockNumerator (f i+L) k : ℝ) / 2^k) c

/-- The denominator enters the bound only through the cost of exceptional targets. -/
def forecastLaw : Prop :=
  ∀ q : ℚ, (q : ℝ) = primeSeries → ∀ N L K k : ℕ, ∀ c : ℝ, 0 ≤ c →
    ∀ f, forecast N L K f → forecastScore N L k c f ≤
      (1 + (K * c / 2^L) * q.den) * (primeTail (2*N+L) - primeTail (N+L))

/-- Any fixed future depth suffices. Both the capacity and cap may grow. -/
def forecastCriterion : Prop :=
  (∃ (k : ℕ) (L K : ℕ → ℕ) (c : ℕ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ N, 0 ≤ c N) ∧
    Tendsto (fun N ↦ (L N : ℝ) / N) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ K N * c N / 2^(L N)) atTop (𝓝 0) ∧
    ∃ᶠ N in atTop, ∃ f, forecast N (L N) (K N) f ∧
      (1+δ) * (N * log N) < forecastScore N (L N) k (c N) f) → Irrational primeSeries

end RokickiConstant.GapCarry
