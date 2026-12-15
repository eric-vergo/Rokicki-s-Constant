/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandRow

/-! # Signed pairs inside a fixed residue and distinct pairs in a full grid -/

open Finset Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

noncomputable def pairRow (H u v : ℕ) (A B : ℕ → Prop) (Q : ℕ) :=
  let J := Ioc 0 H
  ∑ a ∈ J ×ˢ J,
    if separate a.1 a.2 u v ∧ A a.1 ∧ B a.2 ∧ a.1 ≡ a.2 [MOD Q] then
      turnRe a.1 * turnRe a.2 else 0

private theorem pair_fibers {Q : ℕ} (hq : 0 < Q) (u v x y : ℕ) (A B : ℕ → Prop) :
    (if separate x y u v ∧ A x ∧ B y ∧ x ≡ y [MOD Q] then turnRe x * turnRe y else 0) =
      ∑ c ∈ range Q, (if x ≠ u ∧ x ≠ v ∧ A x ∧ x ≡ c [MOD Q] then turnRe x else 0) *
        (if y ≠ u ∧ y ≠ v ∧ B y ∧ y ≡ c [MOD Q] then turnRe y else 0) := by
  have hx := Nat.mod_lt x hq
  rw [sum_eq_single_of_mem (x%Q) (mem_range.mpr hx)]
  · have hy : y ≡ x % Q [MOD Q] ↔ x ≡ y [MOD Q] := by
      simp only [Nat.ModEq,Nat.mod_mod]
      exact eq_comm
    have h : x ≡ x % Q [MOD Q] := by simp [Nat.ModEq]
    simp only [h,hy,and_true,ite_mul,mul_ite,zero_mul,mul_zero,← ite_and]
    exact if_congr (by unfold separate; tauto) rfl rfl
  intro c hc hne
  have ne : ¬ x ≡ c [MOD Q] := by
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hc),eq_comm] using hne
  simp [ne]

theorem pairRow_bound (H u v : ℕ) {A B : ℕ → Prop}
    (ha : Progression A) (hb : Progression B) {Q : ℕ} (hq : Squarefree Q) :
    |pairRow H u v A B Q| ≤ (Q:ℝ) * 64 := by
  unfold pairRow
  dsimp only
  simp_rw [pair_fibers (Nat.pos_of_ne_zero hq.ne_zero) u v _ _ A B]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (64:ℝ) ?_).trans_eq
    (by rw [nsmul_eq_mul,card_range]))
  intro c _
  rw [sum_product]
  dsimp only
  have h := (mul_le_mul (rowLaw_proof H u v _ (ha.and (.modEq hq c)))
    (rowLaw_proof H u v _ (hb.and (.modEq hq c)))
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num : (8:ℝ)*8 = 64)
  rw [← abs_mul] at h
  rw [row,row,sum_mul_sum] at h
  convert h using 1
  congr! 12

theorem distinct_pairs (H R : ℕ) (hr : 0 < R) :
    (#{b ∈ Ioc 0 H ×ˢ Ioc 0 H | b.1 ≠ b.2 ∧ b.1 ≡ b.2 [MOD R]}:ℝ) *
      R ≤ 2 * H^2 := by
  let J := Ioc 0 H
  let K := (J ×ˢ J).filter fun b ↦ b.1 ≠ b.2 ∧ b.1 ≡ b.2 [MOD R]
  have hs : K.card ≤ (J ×ˢ (Ioc 0 (H/R) ×ˢ (univ : Finset Bool))).card := by
    refine card_le_card_of_injOn (fun b ↦ (b.1,Nat.dist b.1 b.2 / R,decide (b.1 ≤ b.2))) ?_ ?_
    · rintro ⟨u,v⟩ h
      obtain ⟨h₁,hne,he⟩ := mem_filter.mp h
      obtain ⟨hu,hv⟩ := mem_product.mp h₁
      have hd := (dist_dvd ..).mpr he
      refine mem_product.mpr ⟨hu,mem_product.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,mem_univ _⟩⟩
      · have hp : 0 < Nat.dist u v := by
          simp only [Nat.dist]; dsimp only at hne; omega
        exact (Nat.le_div_iff_mul_le hr).mpr (by simpa using Nat.le_of_dvd hp hd)
      · apply Nat.div_le_div_right
        simp only [J,mem_Ioc] at hu hv
        simp only [Nat.dist]
        omega
    rintro ⟨u,v⟩ hb ⟨x,y⟩ hc he
    have h₁ := Nat.div_mul_cancel ((dist_dvd ..).mpr (mem_filter.mp hb).2.2)
    have h₂ := Nat.div_mul_cancel ((dist_dvd ..).mpr (mem_filter.mp hc).2.2)
    simp only [Prod.mk.injEq,decide_eq_decide] at he
    have hg := congrArg (· * R) he.2.1
    simp only [Nat.dist] at hg h₁ h₂
    exact Prod.ext he.1 (by dsimp; omega)
  rw [card_product,card_product,card_univ,Fintype.card_bool,Nat.card_Ioc,
    Nat.sub_zero,Nat.card_Ioc,Nat.sub_zero] at hs
  have hh : K.card * R ≤ 2 * H^2 := by
    calc
      _ ≤ H*(H/R*2)*R := Nat.mul_le_mul_right _ hs
      _ = 2*H*(H/R*R) := by ring
      _ ≤ 2*H*H := Nat.mul_le_mul_left _ (Nat.div_mul_le_self H R)
      _ = _ := by ring
  exact_mod_cast hh

end RokickiConstant.MarkedMoments.Lag.Band
