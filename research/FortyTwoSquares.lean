/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FortyTwoSquaresTargets
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime

/-! # Quadratic reciprocity ties the tests at three and seven together -/

namespace RokickiConstant.FortyTwoNonresidue

/-- Each of the two square statuses is equivalent to the same congruence modulo four. -/
theorem isSquare_iff_mod_four {P q : ℕ} (hp : P.Prime) (h42 : P % 42 = 1)
    (hq : q = 3 ∨ q = 7) : IsSquare (q : ZMod P) ↔ P % 4 = 1 := by
  have hprime : q.Prime := by rcases hq with rfl | rfl <;> decide
  have h3 : q % 4 = 3 := by rcases hq with rfl | rfl <;> decide
  have hq1 : P % q = 1 := by rcases hq with rfl | rfl <;> omega
  have hn : P ≠ q := by rcases hq with rfl | rfl <;> omega
  have hmod : P % 4 = 1 ∨ P % 4 = 3 := by omega
  have : Fact P.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hprime⟩
  have hu : (P : ZMod q) = 1 := by rw [← ZMod.natCast_mod P q, hq1, Nat.cast_one]
  have hsq : IsSquare (P : ZMod q) := ⟨1, by simp [hu]⟩
  rcases hmod with h | h
  · exact iff_of_true ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := P) (q := q) h (by omega)).mpr hsq) h
  · have H := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := P) (q := q) h h3 hn
    simp [H, hsq, h]

/-- The constraint already holds before requiring that two be a 42nd power. -/
theorem three_iff_seven {P : ℕ} (hp : P.Prime) (h42 : P % 42 = 1) :
    IsSquare (3 : ZMod P) ↔ IsSquare (7 : ZMod P) :=
  (isSquare_iff_mod_four (q := 3) hp h42 (Or.inl rfl)).trans
    (isSquare_iff_mod_four (q := 7) hp h42 (Or.inr rfl)).symm

/-- Explicit eligible primes realize each of the two diagonal sign patterns. -/
theorem both_patterns_occur :
    (eligible 2143 ∧ ¬ IsSquare (3 : ZMod 2143) ∧ ¬ IsSquare (7 : ZMod 2143)) ∧
    (eligible 21169 ∧ IsSquare (3 : ZMod 21169) ∧ IsSquare (7 : ZMod 21169)) := by
  have hp : Nat.Prime 2143 := by norm_num
  have hq : Nat.Prime 21169 := by norm_num
  refine ⟨⟨⟨hp, by decide, 26, by decide +kernel⟩, ?_, ?_⟩,
    ⟨⟨hq, by decide, 213, by decide +kernel⟩, ?_, ?_⟩⟩
  · exact mt (isSquare_iff_mod_four (q := 3) hp (by decide) (Or.inl rfl)).mp (by decide)
  · exact mt (isSquare_iff_mod_four (q := 7) hp (by decide) (Or.inr rfl)).mp (by decide)
  · exact (isSquare_iff_mod_four (q := 3) hq (by decide) (Or.inl rfl)).mpr (by decide)
  · exact (isSquare_iff_mod_four (q := 7) hq (by decide) (Or.inr rfl)).mpr (by decide)

end RokickiConstant.FortyTwoNonresidue
