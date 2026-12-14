/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCarryMean
import Mathlib.Algebra.Order.Round

/-! # Natural scale of the positive residue test and its binary orbit -/

open Filter Finset Topology Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- All-prime tails on index shells, including shifts of sublinear length. -/
def shellTailLaw : Prop :=
  ∀ L : ℕ → ℕ, Tendsto (fun N ↦ (L N : ℝ) / N) atTop (𝓝 0) →
    Tendsto (fun N : ℕ ↦ (primeTail (2*N+L N) - primeTail (N+L N)) /
      (N * log N)) atTop (𝓝 1)

noncomputable def circleDist (x : ℝ) : ℝ := |x - round x|

noncomputable def centeredMean (b N L : ℕ) : ℝ :=
  (∑ n ∈ Ico N (2*N), circleDist ((carryResidue b n L : ℝ) / 2^L)) / N

noncomputable def binaryMean (b N : ℕ) : ℝ :=
  (∑ n ∈ Ico N (2*N), circleDist (2^n * (b * primeSeries))) / N

/-- At depths above the logarithmic scale, centering exactly removes the
discontinuity in the choice of a positive representative. -/
def orbitMeanLaw : Prop :=
  ∀ (b : ℕ) (L : ℕ → ℕ), Tendsto (fun N ↦ (L N : ℝ) / N) atTop (𝓝 0) →
    Tendsto (fun N : ℕ ↦ log N / 2^L N) atTop (𝓝 0) →
    Tendsto (fun N ↦ centeredMean b N (L N) - binaryMean b N) atTop (𝓝 0)

end RokickiConstant.GapCarry
