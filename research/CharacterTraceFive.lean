/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterTraceComplex
import research.CharacterOrbitFive

/-! # The order-five example modulo eleven with fixed value at two -/

open ComplexConjugate
namespace RokickiConstant

private def fifthExponent (r : ZMod 11) : ℕ := [0,0,1,3,2,4,4,2,3,1,0][r.val]!

/-- For any chosen primitive fifth root, the character modulo eleven sending 2 to that root.
The exponent table is the discrete logarithm to base 2 reduced modulo five on the units. -/
noncomputable def fifthCharacterEleven {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    DirichletCharacter K 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine { toFun := fun r ↦ if r=0 then 0 else ζ^(fifthExponent r)
           map_one' := ?_, map_mul' := ?_, map_nonunit' := ?_ }
  · rw [if_neg one_ne_zero,show fifthExponent 1=0 by decide,pow_zero]
  · intro r s
    by_cases hr : r=0
    · simp [hr]
    by_cases hs : s=0
    · simp [hs]
    simp only [if_neg hr,if_neg hs,if_neg (mul_ne_zero hr hs)]
    have he : ∀ r s : ZMod 11, r≠0 → s≠0 →
        fifthExponent (r*s) = (fifthExponent r + fifthExponent s)%5 := by decide +kernel
    rw [he r s hr hs,← pow_add,hζ.eq_orderOf]
    exact pow_mod_orderOf _ _
  · intro r hr
    rw [if_pos (show r=0 by simpa using hr)]

@[simp] theorem fifthCharacterEleven_two {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    fifthCharacterEleven hζ (2 : ZMod 11) = ζ := by
  change (if (2:ZMod 11)=0 then 0 else ζ^fifthExponent 2) = _
  rw [if_neg (by decide),show fifthExponent 2=1 by decide,pow_one]

theorem orderOf_fifthCharacterEleven {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    orderOf (fifthCharacterEleven hζ)=5 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let χ := fifthCharacterEleven hζ
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply MulChar.ext
    intro u
    rw [MulChar.pow_apply_coe,MulChar.one_apply_coe]
    change (if (u:ZMod 11)=0 then 0 else ζ^fifthExponent u)^5 = 1
    rw [if_neg u.ne_zero,pow_right_comm,hζ.pow_eq_one,one_pow]
  · let u := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 11)
    have hval : χ u=ζ := by change fifthCharacterEleven hζ (2:ZMod 11)=_; simp
    have h := congrArg (fun ψ : DirichletCharacter K 11 ↦ ψ u) (pow_orderOf_eq_one χ)
    change (χ^orderOf χ) u = (1:DirichletCharacter K 11) u at h
    rw [MulChar.pow_apply_coe,MulChar.one_apply_coe,hval] at h
    exact (hζ.pow_eq_one_iff_dvd _).mp h

/-- The standard primitive fifth root in the complex plane. -/
noncomputable abbrev fifthRoot : ℂ := Complex.exp (2*Real.pi*Complex.I/5)

/-- The specified order-five character modulo eleven with χ(2)=exp(2πi/5). -/
noncomputable abbrev explicitFifthCharacter : DirichletCharacter ℂ 11 :=
  fifthCharacterEleven (Complex.isPrimitiveRoot_exp 5 (by decide))

/-- One and four explicit Fourier-weighted readings of the very same character are
rationally independent. The row j has coefficients ζ^(tj), for j=0,1,2,3. -/
theorem ShiuHypothesis.fifth_weightedPowers_independent (H : ShiuHypothesis 11)
    {b : ℕ} (hb : 2≤b) :
    LinearIndependent ℚ (fun j : Option (Fin 4) ↦ j.elim (1:ℂ) fun i ↦
      ∑ t : (ZMod 5)ˣ, fifthRoot^((t:ZMod 5).val*(i:ℕ)) *
        complexCharacterReading (explicitFifthCharacter^(t:ZMod 5).val) b) := by
  let F := complexCharacterField 5
  let ζ : F := ⟨fifthRoot,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hζ : IsPrimitiveRoot ζ 5 :=
    (show IsPrimitiveRoot (F.val ζ) 5 from Complex.isPrimitiveRoot_exp 5 (by decide)).of_map_of_injective F.val.injective
  let P := hζ.powerBasis ℚ
  have hd : P.dim=4 := by
    rw [← P.finrank,IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat
      (show 0<5 by decide))]
    decide
  let e := P.basis.reindex (finCongr hd)
  have he (i : Fin 4) : e i = ζ^(i:ℕ) := by
    rw [Module.Basis.reindex_apply,P.basis_eq_pow,IsPrimitiveRoot.powerBasis_gen]
    rfl
  have hχ := orderOf_fifthCharacterEleven (Complex.isPrimitiveRoot_exp 5 (by decide))
  obtain ⟨_,_,_,_,hi⟩ := H.complexCharacterTraceRank (by decide : 1<5) hb explicitFifthCharacter hχ e
  have heq : (fun j : Option (Fin 4) ↦ j.elim (1:ℂ) (fun i ↦
      characterWeightedPowers 5 F.val (e i) explicitFifthCharacter b)) =
      (fun j : Option (Fin 4) ↦ j.elim (1:ℂ) fun i ↦
        ∑ t : (ZMod 5)ˣ, fifthRoot^((t:ZMod 5).val*(i:ℕ)) *
          complexCharacterReading (explicitFifthCharacter^(t:ZMod 5).val) b) := by
    funext j
    cases j with
    | none => rfl
    | some i =>
      simp only [Option.elim,characterWeightedPowers]
      simp only [he,map_pow,characterTraceAutomorphism_apply_root _ hζ.pow_eq_one,
        ← pow_mul]
      rfl
  rw [← heq]
  exact hi

end RokickiConstant
