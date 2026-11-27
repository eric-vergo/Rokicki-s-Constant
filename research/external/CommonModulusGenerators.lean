/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.Shiu
import research.CommonModulusGenerators

/-! # Rational relations among native character generator readings -/

namespace RokickiConstant.External

open Classical in
/-- Precisely the scaled totals at every nontrivial lifted subgroup must vanish for a
rational combination of native generator sums to be rational. -/
theorem exists_sum_nativeGeneratorReading_eq_ratCast_iff {ι : Type*} [Fintype ι]
    {q : ι → ℕ} [∀ i, NeZero (q i)] {Q b : ℕ} [NeZero Q]
    (hq : ∀ i, q i ∣ Q) (hb : 2 ≤ b) (C : ∀ i, CharacterCyclicSubgroup (q i)) (c : ι → ℚ) :
    (∃ r : ℚ, (∑ i, (c i : ℂ) * characterGeneratorReading b (C i)) = r) ↔
    ∀ S : CharacterCyclicSubgroup Q, S.val ≠ ⊥ →
      (∑ i with (liftCharacterSubgroup (hq i) (C i)).val = S.val,
        c i / b ^ exceptionalPrimeCount (q i) Q) = 0 :=
  (shiuHypothesis (NeZero.pos Q)).exists_sum_nativeGeneratorReading_eq_ratCast_iff hq hb C c

end RokickiConstant.External

#print axioms RokickiConstant.External.exists_sum_nativeGeneratorReading_eq_ratCast_iff
#print axioms RokickiConstant.nativeGeneratorTransfer
