/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.Shiu
import research.CharacterCyclotomicRestriction

/-! # Unconditional rational coordinate rank of a prime character series -/

namespace RokickiConstant.External

variable {K ι : Type*} [Field K] [CharZero K] {q b h : ℕ} [NeZero q]

/-- One and the rational coordinate series of an exact-order character at successive coprime
primes are linearly independent over the rationals, in any integer base at least two. -/
theorem characterCoordinateRank [Finite ι] [IsCyclotomicExtension {h} ℚ K]
    (χ : DirichletCharacter K q) (hh : 1 < h) (hχ : orderOf χ = h)
    (e : Module.Basis ι ℚ K) (hb : 2 ≤ b) : CharacterCoordinateRank e χ b :=
  (shiuHypothesis (Nat.pos_of_neZero q)).characterCoordinateRank hb hh χ hχ e

omit [CharZero K] in
/-- The coprime primes realize each of the roots of unity of the given order dividing `h`. -/
theorem character_range_coprimePrime_eq_roots (χ : DirichletCharacter K q)
    (hh : 0 < h) (hχ : orderOf χ = h) :
    Set.range (fun n ↦ χ (coprimePrimeUnit q n)) = {x : K | x ^ h = 1} :=
  (shiuHypothesis (Nat.pos_of_neZero q)).character_range_coprimePrime_eq_roots χ hh hχ

/-- Modulo eleven there is an order-five character for which every rational basis of the
fifth cyclotomic field yields four independent coordinate readings together with one. -/
theorem exists_characterCoordinateRank_five_mod_eleven [Finite ι]
    [IsCyclotomicExtension {5} ℚ K] (e : Module.Basis ι ℚ K) (hb : 2 ≤ b) :
    ∃ χ : DirichletCharacter K 11, orderOf χ = 5 ∧ CharacterCoordinateRank e χ b := by
  obtain ⟨χ, hχ⟩ := exists_character_order_five_mod_eleven
    (IsCyclotomicExtension.zeta_spec 5 ℚ K)
  exact ⟨χ, hχ, characterCoordinateRank χ (by decide : 1 < 5) hχ e hb⟩

/-- The coordinate theorem for a complex character of any conductor, in the embedded
cyclotomic field. The restricted character agrees at every residue, including nonunits. -/
theorem exists_complexCharacterCoordinateRank (χ : DirichletCharacter ℂ q)
    (hh : 1 < h) (hχ : orderOf χ = h) (hb : 2 ≤ b) [Finite ι]
    (e : Module.Basis ι ℚ (complexCharacterField h)) :
    ∃ ψ : DirichletCharacter (complexCharacterField h) q,
      (∀ x, (ψ x : ℂ) = χ x) ∧ orderOf ψ = h ∧ CharacterCoordinateRank e ψ b :=
  (shiuHypothesis (Nat.pos_of_neZero q)).exists_complexCharacterCoordinateRank χ hh hχ hb e

end RokickiConstant.External

#print axioms RokickiConstant.External.characterCoordinateRank
#print axioms RokickiConstant.External.character_range_coprimePrime_eq_roots
#print axioms RokickiConstant.External.exists_characterCoordinateRank_five_mod_eleven
#print axioms RokickiConstant.External.exists_complexCharacterCoordinateRank
