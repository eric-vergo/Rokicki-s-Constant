/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin

/-! # Local feasibility for two-gap transitions, with no primality assumption -/

namespace RokickiConstant.GapCarry

/-- In two steps the additive innovation is 2g+g'. All even innovations
are possible using numbers coprime to the fixed wheel, in span below 2D. -/
def localStrideLaw : Prop :=
  ∀ P D p q : ℕ, 0 < P → 4*P < D → 2 ∣ D → (2*P).Coprime p → q < D → 2 ∣ q →
    ∃ g g' : ℕ, 0 < g ∧ g ≤ 2*P ∧ 0 < g' ∧ 2 ∣ g ∧ 2 ∣ g' ∧
      (2*P).Coprime (p+g) ∧ (2*P).Coprime (p+g+g') ∧ 2*g+g' = q+D ∧ g+g' < 2*D

end RokickiConstant.GapCarry
