/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTargets

/-! # Uniform lower bound for squared leads across logarithmic window widths -/

open Real Filter
namespace RokickiConstant.MarkedMoments

/-- Every physical width up to any fixed log power, including non-monotone choices. -/
def uniformShellLaw : Prop :=
  ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H → (H : ℝ) ≤ (log n)^A →
    (H : ℝ) * n / 4 ≤ shellEnergy n H

end RokickiConstant.MarkedMoments
