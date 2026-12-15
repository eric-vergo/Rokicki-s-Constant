/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandPair

/-! # Four signed offsets before removing one diagonal -/

open Finset Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

noncomputable def openTerm (A B C D : ℕ → Prop) (Q R S T U V x y u v : ℕ) :=
  if u ≠ v ∧ separate x y u v ∧ A x ∧ B y ∧ C u ∧ D v ∧ x ≡ y [MOD Q] ∧
      u ≡ v [MOD R] ∧ links S T U V x y u v then
    turnRe x * turnRe y * turnRe u * turnRe v else 0

private theorem fix_pair (H : ℕ) {A B C D : ℕ → Prop} (ha : Progression A) (hb : Progression B)
    {Q R S T U V : ℕ} (hq : Squarefree Q) (hs : Squarefree S) (ht : Squarefree T)
    (hu : Squarefree U) (hv : Squarefree V) (u v : ℕ) :
    |∑ a ∈ Ioc 0 H ×ˢ Ioc 0 H, openTerm A B C D Q R S T U V a.1 a.2 u v| ≤
      if u ≠ v ∧ u ≡ v [MOD R] then (Q:ℝ)*64 else 0 := by
  by_cases h : u ≠ v ∧ u ≡ v [MOD R] ∧ C u ∧ D v
  · let X (x : ℕ) := A x ∧ x ≡ u [MOD S] ∧ x ≡ v [MOD T]
    let Y (y : ℕ) := B y ∧ y ≡ u [MOD U] ∧ y ≡ v [MOD V]
    have hx : Progression X := ha.and ((Progression.modEq hs u).and (.modEq ht v))
    have hy : Progression Y := hb.and ((Progression.modEq hu u).and (.modEq hv v))
    have he :
        (∑ a ∈ Ioc 0 H ×ˢ Ioc 0 H, openTerm A B C D Q R S T U V a.1 a.2 u v) =
          pairRow H u v X Y Q * (turnRe u * turnRe v) := by
      unfold pairRow
      dsimp only
      rw [sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [openTerm,links,X,Y,ite_mul,zero_mul,mul_assoc]
      exact if_congr (by tauto) rfl rfl
    rw [if_pos ⟨h.1,h.2.1⟩,he,abs_mul,abs_mul]
    have h₁ := (mul_le_mul (turn_abs_le u) (turn_abs_le v) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
    exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans (pairRow_bound H u v hx hy hq)
  have hz (x y : ℕ) : openTerm A B C D Q R S T U V x y u v = 0 := by
    unfold openTerm
    exact if_neg (by tauto)
  simp only [hz,sum_const_zero,abs_zero]
  split <;> positivity

theorem openGrid_bound (H : ℕ) {A B : ℕ → Prop} (C D : ℕ → Prop)
    (ha : Progression A) (hb : Progression B) {Q R S T U V : ℕ} (hq : Squarefree Q)
    (hr : Squarefree R) (hs : Squarefree S) (ht : Squarefree T) (hu : Squarefree U)
    (hv : Squarefree V) (hqr : Q ≤ R) :
    |∑ a ∈ Ioc 0 H ×ˢ Ioc 0 H, ∑ b ∈ Ioc 0 H ×ˢ Ioc 0 H,
      openTerm A B C D Q R S T U V a.1 a.2 b.1 b.2| ≤ 128 * (H:ℝ)^2 := by
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun b _ ↦
    fix_pair H ha hb hq hs ht hu hv b.1 b.2).trans ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  have h₁ := distinct_pairs H R (Nat.pos_of_ne_zero hr.ne_zero)
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqr) (Nat.cast_nonneg _)).trans h₁)
    (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_
  ring

end RokickiConstant.MarkedMoments.Lag.Band
