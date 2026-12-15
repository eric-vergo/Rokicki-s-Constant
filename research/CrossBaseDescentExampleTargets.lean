/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeTargets

/-! # Testing the number of predecessors needed for descent -/

namespace RokickiConstant.CrossBase

/-- At period sixteen two equations with the same fixed reading can
hold without a third predecessor, even allowing nonperiodic candidates. -/
def twoStepsInsufficient : Prop :=
  ∃ v w u : ℕ → ℕ,
    (∀ a ∈ [v, w, u], (∀ i, a i ≤ 1) ∧ Function.Periodic a 16 ∧
      binaryTail a 0 ∈ Set.Ioo 0 1) ∧
    binaryTail v 0 ≠ binaryTail w 0 ∧
    IntCongr (3 * binaryTail v 0) (expansionTail 4 v 0 - expansionTail 4 w 0) ∧
    IntCongr (3 * (binaryTail v 0 - binaryTail w 0))
      (expansionTail 4 v 0 - expansionTail 4 u 0) ∧
    ¬ ∃ z : ℕ → ℕ, (∀ i, z i ≤ 1) ∧ IntCongr (3 * (binaryTail v 0 - binaryTail u 0))
      (expansionTail 4 v 0 - expansionTail 4 z 0)

end RokickiConstant.CrossBase
