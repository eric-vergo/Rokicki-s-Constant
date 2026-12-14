/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MixedPowerTargets

/-! # Transcendence tests from equal blocks of odd prime residues -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- Two length-`L` blocks agree at distinct starts bounded by a fixed multiple
of their length. Overlap is allowed, with no lower bound on the lag. -/
def earlyRepeats : Prop :=
  ∃ C : ℕ, ∃ᶠ L : ℕ in atTop, ∃ u v : ℕ, u < v ∧ v ≤ C * L ∧
    ∀ i < L, rokickiDigit (u+i) = rokickiDigit (v+i)

/-- The length-`L` words of the actual prime digits have linear complexity
along an unbounded sequence of lengths. -/
def linearSubsequence : Prop :=
  ∃ C : ℕ, ∃ᶠ L : ℕ in atTop,
    Nat.card (Set.range (fun n (i : Fin L) ↦
      (⟨rokickiDigit (n+i), Nat.lt_succ_of_le (rokickiDigit_le_one _)⟩ : Fin 2))) ≤ C * L

/-- The symmetric criterion is applicable to these repetitions. -/
def repeatApproximationLaw : Prop :=
  earlyRepeats → mixedApproximation rokickiConstant

/-- The two sufficient conditions for transcendence. -/
def repeatTestLaw : Prop :=
  (earlyRepeats → Transcendental ℚ rokickiConstant) ∧
    (linearSubsequence → Transcendental ℚ rokickiConstant)

end RokickiConstant.MixedPower
