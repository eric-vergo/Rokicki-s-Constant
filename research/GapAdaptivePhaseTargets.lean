/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapMovingPhaseTargets

/-! # A diagonal choice of shells for all fixed phase tests -/

open Filter Real
namespace RokickiConstant.GapCarry

/-- Advancing the factorial period along chosen shells is exactly the fixed-period
hypothesis. The chosen factorial may lag behind the explicit moving period. -/
def adaptivePhaseLaw : Prop :=
  (∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
    log N * phaseCollision N t ≤ 8/9 + ε) ↔
  ∃ F : ℕ → ℕ, StrictMono F ∧ ∀ k : ℕ, k.factorial ∣ collisionPeriod (F k) ∧
    log (F k) * phaseCollision (F k) k.factorial ≤ 8/9 + 1/((k:ℝ)+1)

end RokickiConstant.GapCarry
