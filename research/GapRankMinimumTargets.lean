/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankTargets

/-! # Minimum mean zero-based rank of the actual prime signatures -/

open Finset Filter Real Topology
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries

/-- Least total assignment cost, with no coupling between the phases. -/
noncomputable def shortRankSum (N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ f, shortCode N f ∧ (∑ i ∈ Ico N (2*N), f i) = m}

noncomputable def shortRank (N : ℕ) : ℝ := (shortRankSum N:ℝ) / N

/-- Exponent one unconditionally. -/
def shortRankExponent : Prop :=
  Tendsto (fun N : ℕ ↦ log (shortRank N) / log (log N)) atTop (𝓝 1)

/-- The remaining issue is the leading factor. -/
def shortRankLimsup : Prop :=
  1/2 ≤ limsup (fun N : ℕ ↦ shortRank N / log N) atTop → Irrational primeSeries

end RokickiConstant.GapCarry
