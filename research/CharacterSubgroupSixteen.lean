/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterSubgroupRank

/-! # The six independent cyclic-subgroup readings modulo sixteen -/

namespace RokickiConstant

open Finset

private theorem cyclicSubgroup_card_eq_powerSets {G A : Type*} [Group G] [Group A] [Fintype A]
    [DecidableEq A] (f : G ≃* A) {N : ℕ} (hN : Fintype.card A ≤ N) :
    Nat.card (Set.range (@Subgroup.zpowers G _)) =
      (univ.image fun a : A ↦ (range N).image (a ^ ·)).card := by
  classical
  let T (a : A) := (range N).image (a ^ ·)
  have hT (a : A) : (T a : Set A) = (Subgroup.zpowers a : Set A) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, -, rfl⟩ := mem_image.mp hx
      exact Subgroup.npow_mem_zpowers _ _
    · intro hx
      let E := finEquivZPowers (isOfFinOrder_of_finite a)
      obtain ⟨j, hj⟩ := E.surjective ⟨x, hx⟩
      refine mem_image.mpr ⟨j, mem_range.mpr (j.isLt.trans_le ?_), congrArg Subtype.val hj⟩
      exact (orderOf_le_card_univ (x := a)).trans hN
  let F (C : Set.range (@Subgroup.zpowers G _)) : Finset A :=
    (C.val.map f.toMonoidHom).carrier.toFinset
  have hF (a : G) : F ⟨Subgroup.zpowers a, a, rfl⟩ = T (f a) := by
    apply Finset.coe_injective
    change (((Subgroup.zpowers a).map f.toMonoidHom : Set A).toFinset : Set A) = _
    rw [Set.coe_toFinset, MonoidHom.map_zpowers]
    exact (hT (f a)).symm
  have hinj : Function.Injective F := by
    intro C D hd
    apply Subtype.ext
    apply Subgroup.map_injective (f := f.toMonoidHom) f.injective
    apply SetLike.coe_injective
    have he := congrArg (fun s : Finset A ↦ (s : Set A)) hd
    change (((C.val.map f.toMonoidHom : Set A).toFinset : Set A)) =
      (((D.val.map f.toMonoidHom : Set A).toFinset : Set A)) at he
    simpa only [Set.coe_toFinset] using he
  have hrange : Set.range F = (univ.image T : Finset _) := by
    ext s
    constructor
    · rintro ⟨⟨_, a, rfl⟩, rfl⟩
      exact mem_image.mpr ⟨f a, mem_univ _, (hF a).symm⟩
    · intro hs
      obtain ⟨a, -, rfl⟩ := mem_image.mp hs
      obtain ⟨g, rfl⟩ := f.surjective a
      exact ⟨_, hF g⟩
  rw [Nat.card_congr (Equiv.ofInjective F hinj), hrange, Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

/-- Modulo sixteen, the full generator family has six members. -/
theorem card_characterCyclicSubgroup_sixteen : Nat.card (CharacterCyclicSubgroup 16) = 6 := by
  obtain ⟨f⟩ := DirichletCharacter.mulEquiv_units ℂ 16
  rw [cyclicSubgroup_card_eq_powerSets f (N := 8) (by decide)]
  decide

end RokickiConstant
