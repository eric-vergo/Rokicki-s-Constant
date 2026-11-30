/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # The exceptional square test at five on tenth-power eligible prime moduli -/

namespace RokickiConstant.TenthNonresidue

/-- Every prime congruent to one modulo ten sees five as a square. -/
theorem isSquare_five {P : ℕ} (hp : P.Prime) (hc : P % 10 = 1) :
    IsSquare (5 : ZMod P) := by
  have : Fact P.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := P)
    (by decide) (by omega)
  have hp5 : (P : ZMod 5) = 1 := by
    rw [← ZMod.natCast_mod P 5, show P % 5 = 1 by omega]
    exact Nat.cast_one
  apply h.mp
  rw [hp5]
  exact ⟨1, by simp⟩

end RokickiConstant.TenthNonresidue

#print axioms RokickiConstant.TenthNonresidue.isSquare_five
