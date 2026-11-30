/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.Defs

/-! # Localizing consecutive prime residues in dyadic windows -/

open Filter

namespace RokickiConstant.Stammer

/-- Every sufficiently late dyadic window enlarged by a fixed span contains a prescribed
constant prime-residue word. The tuple span depends only on the length and the modulus. -/
def dyadicPrimeRunLaw : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℕ, ∀ q : ℕ, 0 < q → ∀ b : ℕ, b.Coprime q →
    ∀ᶠ X : ℕ in atTop, ∃ r : ℕ, ∀ j < m,
      let p := Nat.nth Nat.Prime (r+j)
      X ≤ p ∧ p ≤ 2*X + q*C ∧ p ≡ b [MOD q]

end RokickiConstant.Stammer
