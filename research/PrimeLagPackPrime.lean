/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPackScale
import research.PrimeLagPackCharge

/-! # From one lower bound at the common displacement to simultaneous digit counts -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

private theorem match_lower {ε c : ℝ} (hc : c ≤ 1)
    {n g : ℕ} (h : 0 < g → c*n ≤ (g:ℝ)^(1+ε)*lagCount n g 0) :
    c*n ≤ (max 1 g:ℕ) * ((max 1 g:ℕ):ℝ)^ε * lagMatches n g := by
  rcases Nat.eq_zero_or_pos g with hg|hg
  · subst g
    have he : lagMatches n 0 = n := by
      simp [lagMatches,Nat.card_Ico,show 2*n-n=n by omega]
    simpa only [he,max_eq_left (by decide : 0 ≤ (1:ℕ)),Nat.cast_one,Real.one_rpow,one_mul] using
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n))
  have hu : lagCount n g 0 ≤ lagMatches n g := by
    unfold lagCount lagMatches
    refine card_le_card fun i hi ↦ ?_
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,h₁.trans h₂.symm⟩
  rw [max_eq_right hg]
  refine (h hg).trans ?_
  rw [Real.rpow_add (by positivity : 0 < (g:ℝ)),Real.rpow_one]
  gcongr

theorem core_of_nearLinear (hb : lagProgressions) (h : primeLagNearLinearLaw) : coreLaw := by
  intro ε he
  obtain ⟨c,hc,hn⟩ := h ε he
  let b := min 1 c
  have hb₀ : 0 < b := lt_min zero_lt_one hc
  refine ⟨b/64,by positivity,fun A ha ↦ ?_⟩
  filter_upwards [hn A ha,small_balance hb hb₀ he A] with n hl hr D hD S hs hu
  obtain ⟨d,hd,hm⟩ := exists_max_image S (fun j ↦ lagMatches n j + 2*j) hs
  obtain ⟨g,hg,hg',hv⟩ := chargeLaw_proof n D _ S hs hu hm
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hu hd)
  let u := max 1 g
  have he₁ : b*n ≤ (u:ℝ)*(u:ℝ)^ε * lagMatches n g :=
    match_lower (min_le_left _ _) fun hp ↦
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans
        (hl g hp ((Nat.cast_le.mpr hg').trans hD) 0 (by decide))
  have he₂ : (S.card:ℝ)*u*lagMatches n g ≤
      16*(D:ℝ)*(lagMatches n d + 2*d : ℕ) := by exact_mod_cast hv
  have he₃ := mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg (α := ℝ) S.card)
  have he₄ := mul_le_mul_of_nonneg_left he₂ (by positivity : 0 ≤ (u:ℝ)^ε)
  have he₅ := le_mul_of_one_le_left (by positivity : 0 ≤ b*(n:ℝ))
    (by exact_mod_cast hs.card_pos : (1:ℝ) ≤ S.card)
  refine ⟨g,hg,hg',d,hd,fun a ha' ↦ ?_⟩
  have he₆ := hr D hD u d a (max_le (h₁.trans h₂) hg') h₂ ha'
  change b / 64 * S.card * n ≤ (D:ℝ) * (u:ℝ)^ε * lagCount n d a
  linarith only [he₃,he₄,he₅,he₆]

end RokickiConstant.MarkedMoments.Lag.Packing
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.core_of_nearLinear
