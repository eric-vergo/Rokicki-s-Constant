/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DampedRaceTargets

/-! # Distinguishing all pair frequencies from normality -/

open Filter Topology Finset
namespace RokickiConstant
open GapWords

/-- Every pair of symbols has frequency one quarter at each positive lag. -/
def pairCounterLaw : Prop :=
  ∃ x : ℕ → Bit, ¬ Normal x ∧ ∀ d : ℕ, 0 < d → ∀ a b : Bit,
    Tendsto (fun N : ℕ ↦
      (#{i ∈ range N | x i = a ∧ x (i+d) = b} : ℝ) / N) atTop (𝓝 (1/4))

end RokickiConstant
