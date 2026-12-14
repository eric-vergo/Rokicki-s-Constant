/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapForecastTargets

/-! # Simultaneous denominator test from a single forecast -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- The extended residue written in the units of the earlier packet. -/
noncomputable def extendedCost (b i L k : ℕ) : ℝ :=
  ((carryResidue b i (L+k) : ℝ) + b * (blockNumerator (i+L) k : ℝ)) / 2^k

/-- A purely finite comparison with one longer packet per visit. -/
def forecastWrapLaw : Prop :=
  ∀ b N L K k : ℕ, 0 < K → ∀ c : ℝ, K * (b : ℝ) * c ≤ 2^L →
    ∀ f, forecast N L K f → b * forecastScore N L k c f ≤
      ∑ i ∈ Ico N (2*N), extendedCost b i L k

/-- One score above the true shell budget excludes every b with Kbc ≤ D. -/
def forecastCutoffLaw : Prop :=
  ∀ q : ℚ, (q : ℝ) = primeSeries → ∀ N L K k : ℕ, 0 < K → ∀ c : ℝ,
    ∀ f, forecast N L K f → primeTail (2*N+L) - primeTail (N+L) < forecastScore N L k c f →
      (2 : ℝ)^L < K * (q.den : ℝ) * c

end RokickiConstant.GapCarry
