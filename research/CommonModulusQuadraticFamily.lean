/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CommonModulusQuadratic

/-! # Independence of the entire family of primitive quadratic readings -/

namespace RokickiConstant

/-- Every finite set of native readings can be tested at its own common multiple. This gives
joint independence with one for an arbitrarily indexed family of distinct primitive characters. -/
theorem nativeQuadraticRank_of_forall_shiu {ι : Type*} {q : ι → ℕ} [∀ i, NeZero (q i)]
    {χ : ∀ i, DirichletCharacter ℚ (q i)} {b : ℕ} (H : ∀ Q, 0 < Q → ShiuHypothesis Q)
    (hb : 2 ≤ b) (hprim : ∀ i, (χ i).IsPrimitive) (hne : ∀ i, χ i ≠ 1)
    (hinj : Function.Injective (fun i ↦ (⟨q i, χ i⟩ : Σ p : ℕ, DirichletCharacter ℚ p))) :
    NativeQuadraticRank q χ b := by
  classical
  rw [NativeQuadraticRank, linearIndependent_iff_finset_linearIndependent]
  intro s
  let I := {i : ι // some i ∈ s}
  let f (i : I) : s := ⟨some i.val, i.property⟩
  let : Finite I := Finite.of_injective f (fun _ _ he ↦
    Subtype.ext (Option.some.inj (congrArg Subtype.val he)))
  let : Fintype I := Fintype.ofFinite I
  let Q := ∏ i : I, q i.val
  let : NeZero Q := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ ↦ NeZero.ne (q i.val))⟩
  have hfinite : NativeQuadraticRank (fun i : I ↦ q i.val) (fun i ↦ χ i.val) b :=
    (H Q (NeZero.pos Q)).commonModulusQuadratic hb
      (fun i ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      (fun i ↦ hprim i.val) (fun i ↦ hne i.val) (hinj.comp Subtype.val_injective)
  let g : s → Option I := fun x ↦ match x with
    | ⟨none, _⟩ => none
    | ⟨some i, hi⟩ => some ⟨i, hi⟩
  have hg (x : s) : (g x).map Subtype.val = x.val := by
    obtain ⟨_ | i, hi⟩ := x <;> rfl
  have hginj : Function.Injective g := fun x y hxy ↦
    Subtype.ext ((hg x).symm.trans ((congrArg (Option.map Subtype.val) hxy).trans (hg y)))
  have hf := (show LinearIndependent ℚ _ from hfinite).comp g hginj
  convert hf using 1
  funext x
  obtain ⟨_ | i, hi⟩ := x <;> rfl

/-- Every primitive nonprincipal rational character, indexed together with its positive
native modulus. -/
abbrev PrimitiveRationalCharacter :=
  {x : Σ q : ℕ, DirichletCharacter ℚ q // x.1 ≠ 0 ∧ x.2.IsPrimitive ∧ x.2 ≠ 1}

instance (i : PrimitiveRationalCharacter) : NeZero i.val.1 := ⟨i.property.1⟩

end RokickiConstant
