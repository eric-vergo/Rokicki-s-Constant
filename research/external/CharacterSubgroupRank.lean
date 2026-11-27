/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.Shiu
import research.CharacterSubgroupSixteen

/-! # Unconditional generator-sum rank for the full character group -/

namespace RokickiConstant.External

/-- All cyclic character subgroups of a modulus give rationally independent prime readings. -/
theorem characterGeneratorRank {q b : ℕ} [NeZero q] (hb : 2 ≤ b) : CharacterGeneratorRank q b :=
  (shiuHypothesis (Nat.pos_of_neZero q)).characterGeneratorRank hb

/-- Modulo sixteen there are precisely six independent generator readings. -/
theorem characterGeneratorRank_sixteen {b : ℕ} (hb : 2 ≤ b) :
    Nat.card (CharacterCyclicSubgroup 16) = 6 ∧ CharacterGeneratorRank 16 b :=
  ⟨card_characterCyclicSubgroup_sixteen, characterGeneratorRank hb⟩

end RokickiConstant.External

#print axioms RokickiConstant.External.characterGeneratorRank
#print axioms RokickiConstant.External.characterGeneratorRank_sixteen
