/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RecurrentPrimeWords
import research.external.Shiu

open Filter

/-- At least `2L` different length-`L` digit words recur among consecutive odd primes. -/
theorem RokickiConstant.External.two_mul_le_card_recurrentPrimeBlocks {L : ℕ} (hL : 1 ≤ L) :
    2 * L ≤ Nat.card {w : Fin L → Fin 2 | ∃ᶠ n in atTop, RokickiConstant.primeBlock L n = w} :=
  (shiuHypothesis (by norm_num : 0 < 4)).two_mul_le_card_recurrentPrimeBlocks hL

#print axioms RokickiConstant.External.two_mul_le_card_recurrentPrimeBlocks
