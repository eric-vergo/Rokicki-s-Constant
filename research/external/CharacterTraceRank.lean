/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterTraceFive
import research.CharacterTracePairs
import research.external.Shiu

/-! # Closed trace identities and cyclotomic field exclusions for character values -/

namespace RokickiConstant.External

variable {q h b : ℕ} [NeZero q] [NeZero h]

/-- On the native coprime-prime enumeration, every basis gives φ(h) independent real traces
together with one, each trace identified with an explicit sum of numerical character powers. -/
theorem complexCharacterTraceRank {ι : Type*} [Finite ι] (hh : 1<h) (hb : 2≤b)
    (χ : DirichletCharacter ℂ q) (hχ : orderOf χ=h)
    (e : Module.Basis ι ℚ (complexCharacterField h)) :
    ∃ ψ : DirichletCharacter (complexCharacterField h) q,
      (∀ x, (ψ x:ℂ)=χ x) ∧ orderOf ψ=h ∧
      (∀ β, (characterTraceReading β ψ b:ℂ) = characterWeightedPowers h (complexCharacterField h).val β χ b) ∧
      LinearIndependent ℚ (fun j : Option ι ↦ j.elim (1:ℂ)
        (fun i ↦ characterWeightedPowers h (complexCharacterField h).val (e i) χ b)) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).complexCharacterTraceRank hh hb χ hχ e

/-- At least one of the primitive-power readings is outside its embedded field of digits. -/
theorem exists_power_outside_complexCharacterField (hh : 1<h) (hb : 2≤b)
    (χ : DirichletCharacter ℂ q) (hχ : orderOf χ=h) :
    ∃ t : (ZMod h)ˣ, complexCharacterReading (χ^(t:ZMod h).val) b ∉ complexCharacterField h :=
  (shiuHypothesis (Nat.pos_of_neZero q)).exists_power_outside_complexCharacterField hh hb χ hχ

/-- At every integer base b≥2, the same character χ modulo eleven sends 2 to the specified
primitive fifth root. Its four explicit weighted sums and one are rationally independent,
and χ or χ² has its numerical value outside the fifth cyclotomic field. -/
theorem explicitFifthCharacter_trace_and_escape (hb : 2≤b) :
    explicitFifthCharacter (2:ZMod 11)=fifthRoot ∧ orderOf explicitFifthCharacter=5 ∧
      LinearIndependent ℚ (fun j : Option (Fin 4) ↦ j.elim (1:ℂ) fun i ↦
        ∑ t : (ZMod 5)ˣ, fifthRoot^((t:ZMod 5).val*(i:ℕ)) *
          complexCharacterReading (explicitFifthCharacter^(t:ZMod 5).val) b) ∧
      (complexCharacterReading explicitFifthCharacter b ∉ complexCharacterField 5 ∨
        complexCharacterReading (explicitFifthCharacter^2) b ∉ complexCharacterField 5) := by
  have hχ := orderOf_fifthCharacterEleven (Complex.isPrimitiveRoot_exp 5 (by decide))
  exact ⟨fifthCharacterEleven_two _,hχ,(shiuHypothesis (by decide : 0<11)).fifth_weightedPowers_independent hb,
    complexCharacterReading_one_or_two_not_mem_of_order_five _ hχ
      (exists_power_outside_complexCharacterField (by decide : 1<5) hb _ hχ)⟩

end RokickiConstant.External

#print axioms RokickiConstant.External.complexCharacterTraceRank
#print axioms RokickiConstant.External.exists_power_outside_complexCharacterField
#print axioms RokickiConstant.External.explicitFifthCharacter_trace_and_escape
