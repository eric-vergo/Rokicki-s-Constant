/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterOrbitTargets

/-! # Integer weights of exact-order character sums -/

namespace RokickiConstant

open Finset

variable {G : Type*} [CommGroup G] [Fintype G]

/-- Summing a complex character over the elements killed by an exponent gives an integer. -/
private theorem exists_int_sum_orderOf_dvd (f : G →* ℂ) (e : ℕ) :
    ∃ t : ℤ, (t : ℂ) = ∑ g : G with orderOf g ∣ e, f g := by
  classical
  let S := (powMonoidHom e : G →* G).ker
  have hsum : (∑ g : G with orderOf g ∣ e, f g) = ∑ g : S, f g :=
    Finset.sum_subtype _ (fun x ↦ by simp [S, orderOf_dvd_iff_pow_eq_one]) f
  rw [hsum]
  by_cases hf : ∀ u : S, f u = 1
  · exact ⟨Fintype.card S, by simp [hf]⟩
  · obtain ⟨u, hu⟩ := not_forall.mp hf
    refine ⟨0, ?_⟩
    have he := Equiv.sum_comp (Equiv.mulLeft u) (fun v : S ↦ f v)
    change (∑ v : S, f (↑(u * v))) = _ at he
    simp only [Subgroup.coe_mul, map_mul, ← mul_sum] at he
    have hz : (f u - 1) * (∑ v : S, f v) = 0 := by rw [sub_mul, he, one_mul, sub_self]
    simpa using ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hu)).symm

/-- For every finite abelian group, the complex character sum restricted to the elements of
one exact positive order is an integer. -/
theorem exists_int_sum_exactOrder (f : G →* ℂ) {e : ℕ} (he : 0 < e) :
    ∃ t : ℤ, (t : ℂ) = ∑ g : G with orderOf g = e, f g := by
  classical
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    obtain ⟨T, hT⟩ := exists_int_sum_orderOf_dvd f e
    have hall (d : ↥e.properDivisors) := ih d (Nat.mem_properDivisors.mp d.property).2
      (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp d.property).1 he)
    choose w hw using hall
    refine ⟨T - ∑ d, w d, ?_⟩
    push_cast
    rw [hT, sub_eq_iff_eq_add]
    simp_rw [hw]
    let F (d : ℕ) := ∑ g : G with orderOf g = d, f g
    change _ = F e + ∑ d : ↥e.properDivisors, F d
    rw [← Finset.sum_subtype e.properDivisors (fun _ ↦ Iff.rfl) F,
      ← Finset.sum_cons Nat.self_notMem_properDivisors, Nat.cons_self_properDivisors he.ne']
    simpa [F, Nat.mem_divisors, he.ne'] using
      (Finset.sum_fiberwise_eq_sum_filter univ e.divisors orderOf f).symm

/-- The weight of an exact-order power orbit at a reduced residue is an integer. -/
theorem exists_int_sum_characterPowers {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : 0 < orderOf χ) {e : ℕ} (he : 0 < e) (u : (ZMod q)ˣ) :
    ∃ z : ℤ, (z : ℂ) = ∑ j ∈ (range (orderOf χ)).filter (fun j ↦ orderOf (χ ^ j) = e),
      (χ ^ j) u := by
  classical
  let G := Subgroup.zpowers χ
  have hf := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hχ, pow_orderOf_eq_one χ⟩
  let E := finEquivZPowers hf
  let : Fintype G := Fintype.ofEquiv _ E
  let f : G →* ℂ :=
    { toFun := fun g ↦ g.val u
      map_one' := MulChar.one_apply_coe _
      map_mul' := fun _ _ ↦ rfl }
  obtain ⟨z, hz⟩ := exists_int_sum_exactOrder f he
  refine ⟨z, hz.trans ?_⟩
  simp only [sum_filter, sum_range]
  rw [← E.sum_comp]
  apply sum_congr rfl
  intro j _
  have ho : orderOf (E j) = orderOf (χ ^ (j : ℕ)) :=
    (orderOf_injective G.subtype Subtype.val_injective (E j)).symm
  rw [ho]
  rfl

end RokickiConstant
