/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitPeakTargets

/-! # Exact scale of sequences attaining the asymptotic maximum -/

open Filter Topology
namespace RokickiConstant

def peakSequenceLaw : Prop :=
  ∀ (r : ℕ → ℝ) (z : ℕ → ℂ), Tendsto r atTop (𝓝[<] 1) → (∀ n, ‖z n‖ = 1) →
    (Tendsto (fun n ↦ (1-r n) * ‖digitSeries (r n*z n)‖) atTop (𝓝 (1/2)) ↔
      Tendsto (fun n ↦ ‖1-z n‖/(1-r n)) atTop (𝓝 0))

end RokickiConstant
