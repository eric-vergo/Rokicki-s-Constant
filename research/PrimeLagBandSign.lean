/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandDistinct

/-! # Cancellation after removing all repeated offsets from a fourfold sum -/

open Finset Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem fix_diag (H : ℕ) (A B D : ℕ → Prop) {C : ℕ → Prop} (hc : Progression C)
    (Q : ℕ) {R S U : ℕ} (T V : ℕ) (hr : Squarefree R) (hs : Squarefree S)
    (hu : Squarefree U) (x v : ℕ) :
    |∑ u ∈ Ioc 0 H, openTerm A B C D Q R S T U V x x u v| ≤ 8 := by
  by_cases h : x ≠ v ∧ A x ∧ B x ∧ D v ∧ x ≡ v [MOD T] ∧ x ≡ v [MOD V]
  · let X (u : ℕ) := C u ∧ u ≡ v [MOD R] ∧ x ≡ u [MOD S] ∧ x ≡ u [MOD U]
    have hX : Progression X := hc.and ((Progression.modEq hr v).and
      ((Progression.rev hs x).and (.rev hu x)))
    have he : (∑ u ∈ Ioc 0 H, openTerm A B C D Q R S T U V x x u v) =
        turnRe x * turnRe x * turnRe v * row H v x X := by
      unfold row
      rw [mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      simp only [openTerm,links,separate,X,mul_ite,mul_zero,Nat.ModEq.refl]
      exact if_congr (by simp only [ne_comm (a := x) (b := u)]; tauto) (by ring) rfl
    rw [he,abs_mul,abs_mul,abs_mul]
    have h₁ := turn_abs_le x
    have h₂ := turn_abs_le v
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (rowLaw_proof H v x X hX)
    exact (mul_le_of_le_one_right (by positivity) h₂).trans
      ((mul_le_of_le_one_right (by positivity) h₁).trans h₁)
  have hz (u : ℕ) : openTerm A B C D Q R S T U V x x u v = 0 := by
    unfold openTerm separate links
    exact if_neg (by tauto)
  simp only [hz,sum_const_zero,abs_zero]
  norm_num

private theorem diag_bound (H : ℕ) (A B D : ℕ → Prop) {C : ℕ → Prop} (hc : Progression C)
    (Q : ℕ) {R S U : ℕ} (T V : ℕ) (hr : Squarefree R) (hs : Squarefree S)
    (hu : Squarefree U) :
    |∑ x ∈ Ioc 0 H, ∑ b ∈ Ioc 0 H ×ˢ Ioc 0 H,
      openTerm A B C D Q R S T U V x x b.1 b.2| ≤ 8 * (H:ℝ)^2 := by
  refine (abs_sum_le_sum_abs ..).trans
    ((sum_le_card_nsmul _ _ ((H:ℝ)*8) ?_).trans_eq ?_)
  · intro x _
    rw [sum_product,sum_comm]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (8:ℝ)
      (fun v _ ↦ fix_diag H A B D hc Q T V hr hs hu x v)).trans_eq ?_)
    simp [nsmul_eq_mul]
  simp only [nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  ring

private theorem grid_diff (H : ℕ) (A B C D : ℕ → Prop) (Q R S T U V : ℕ) :
    fourGrid H A B C D Q R S T U V =
      (∑ a ∈ Ioc 0 H ×ˢ Ioc 0 H, ∑ b ∈ Ioc 0 H ×ˢ Ioc 0 H,
        openTerm A B C D Q R S T U V a.1 a.2 b.1 b.2) -
      ∑ x ∈ Ioc 0 H, ∑ b ∈ Ioc 0 H ×ˢ Ioc 0 H,
        openTerm A B C D Q R S T U V x x b.1 b.2 := by
  unfold fourGrid
  dsimp only
  rw [sum_product,sum_product (f := fun a ↦ ∑ b ∈ Ioc 0 H ×ˢ Ioc 0 H,
    openTerm A B C D Q R S T U V a.1 a.2 b.1 b.2),← sum_sub_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [← sum_erase_eq_sub hx]
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro y hy hn
    have he : y = x := by simpa [hy] using hn
    simp [he]
  · intro y hy hn
    exact (hn (mem_erase.mp hy).2).elim
  intro y _ h₂
  have hne := (mem_erase.mp h₂).1.symm
  refine sum_congr rfl fun b _ ↦ ?_
  unfold openTerm
  exact if_congr (and_iff_right hne) rfl rfl


private theorem grid_swap (H : ℕ) (A B C D : ℕ → Prop) (Q R S T U V : ℕ) :
    fourGrid H A B C D Q R S T U V = fourGrid H C D A B R Q S U T V := by
  unfold fourGrid
  dsimp only
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ ?_
  have h₁ : separate a.1 a.2 b.1 b.2 ↔ separate b.1 b.2 a.1 a.2 := by
    unfold separate
    grind
  have h₂ : links S T U V a.1 a.2 b.1 b.2 ↔ links S U T V b.1 b.2 a.1 a.2 := by
    unfold links
    exact ⟨fun h ↦ ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩,
      fun h ↦ ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩⟩
  exact if_congr (by tauto) (by ring) rfl

private theorem grid_le (H : ℕ) {A B C : ℕ → Prop} (D : ℕ → Prop) (ha : Progression A)
    (hb : Progression B) (hc : Progression C)
    {Q R S T U V : ℕ} (hq : Squarefree Q) (hr : Squarefree R) (hs : Squarefree S)
    (ht : Squarefree T) (hu : Squarefree U) (hv : Squarefree V) (hqr : Q ≤ R) :
    |fourGrid H A B C D Q R S T U V| ≤ 136 * (H:ℝ)^2 := by
  rw [grid_diff]
  exact (abs_sub ..).trans ((add_le_add (openGrid_bound H C D ha hb hq hr hs ht hu hv hqr)
    (diag_bound H A B D hc Q T V hr hs hu)).trans_eq (by ring))

theorem fourGridLaw_proof : fourGridLaw := by
  intro H A B C D ha hb hc hd Q R S T U V hq hr hs ht hu hv
  rcases le_total Q R with h|h
  · exact grid_le H D ha hb hc hq hr hs ht hu hv h
  rw [grid_swap]
  exact grid_le H B hc hd ha hr hq hs hu ht hv h

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.fourGridLaw_proof
