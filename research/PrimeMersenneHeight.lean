/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMersenneHeightTargets
import research.PrimeMersenneSwitch
import research.PrimeLagScale

/-! # A single height bound including the balanced six-place orbit -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private theorem balanced_uniform (hs : orbitSwitchLaw) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ p h : ℕ, 0 < p → 0 < h → p*(2^h-1) ∣ 3 →
      ∀ a : ℕ, a ≤ 1 → c*n ≤ count (p*(rokickiConstant-1/9)) n n h a ∧
        c*n ≤ count (p*(rokickiConstant-1/9)) 0 n h a := by
  obtain ⟨c,hc,h⟩ := hs 1 zero_lt_one
  let W := (6:ℝ)^(2+(1:ℝ))
  have hW : 0 < W := by unfold W; positivity
  have ht : ∀ᶠ n : ℕ in atTop, ∀ p h : ℕ, 0 < p → 0 < h → p*(2^h-1) ∣ 3 →
      ∀ a : ℕ, a ≤ 1 → c*n ≤ W*count (p*(rokickiConstant-1/9)) n n h a := by
    filter_upwards [h 1 zero_le_one,log_top.eventually_ge_atTop 6] with n hn hl p j hp hj hd a ha
    have hx := hn 2 p j le_rfl hp hj (by norm_num; exact hl) hd a ha
    norm_num [W] at hx ⊢
    exact hx
  have hu : Tendsto (fun N : ℕ ↦ N/2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  refine ⟨c/3/W,by positivity,?_⟩
  filter_upwards [ht,hu.eventually ht,eventually_ge_atTop 2] with n hn hn' h₂ p j hp hj hd a ha
  rw [div_mul_eq_mul_div,div_le_iff₀ hW,div_le_iff₀ hW]
  have h₁ : count (p*(rokickiConstant-1/9)) (n/2) (n/2) j a ≤
      count (p*(rokickiConstant-1/9)) 0 n j a := by
    refine card_le_card (filter_subset_filter _ ?_)
    intro i hi
    have := mem_Ico.mp hi
    exact mem_Ico.mpr (by omega)
  have he : (n:ℝ) ≤ 3*((n/2:ℕ):ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  constructor
  · linarith only [hn p j hp hj hd a ha,show 0 ≤ c*n by positivity]
  linarith only [hn' p j hp hj hd a ha,mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) hW.le]

theorem balancedTwoLaw_of_orbit (h : orbitSwitchLaw) : balancedTwoLaw := by
  obtain ⟨c,hc,ht⟩ := balanced_uniform h
  refine ⟨six_weight,fun p j hp hj hd ↦ ⟨c,hc,?_⟩⟩
  filter_upwards [ht] with n hn
  exact hn p j hp hj hd

private theorem period_le_exp (H : ℕ) :
    ((H*(2^H-1):ℕ):ℝ) ≤ exp (2*H) := by
  have hh : (H:ℝ) ≤ exp H := by linarith [Real.add_one_le_exp H]
  have hp : (2:ℝ)^H ≤ exp H := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ exp 1 by linarith [Real.add_one_le_exp 1]) H
    rwa [← exp_nat_mul,mul_one] at he
  rw [two_mul,exp_add,Nat.cast_mul]
  apply mul_le_mul hh _ (Nat.cast_nonneg _) (exp_pos _).le
  exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans (by simpa using hp)

theorem mersenneHeightLaw_of_orbit (hs : orbitSwitchLaw) : mersenneHeightLaw := by
  obtain ⟨c,hc,ht⟩ := balanced_uniform hs
  obtain ⟨κ,hκ,hu⟩ := mersenneSwitchLaw_proof
  let b := min c (1/216)
  refine ⟨b,κ/2,by unfold b; positivity,by positivity,?_⟩
  filter_upwards [ht,hu] with n hn hv H p h hH hL hp hh q P y hd a ha
  rcases eq_or_lt_of_le hH with h₂|h₃
  · subst H
    obtain ⟨ha₁,ha₂⟩ := hn p h hp hh hd a ha
    norm_num [y,P,q] at ha₁ ha₂ ⊢
    have he := mul_le_mul_of_nonneg_right (show b ≤ c from min_le_left ..)
      (Nat.cast_nonneg (α := ℝ) n)
    constructor <;> linarith only [ha₁,ha₂,he,show 0 ≤ c*n by positivity]
  have hx := hv H p h h₃ hp hh ((period_le_exp H).trans (exp_monotone (by linarith))) hd a ha
  have he : b*H*n ≤ ((H:ℝ)-2)*n/72 := by
    rw [mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have h₀ : 3 ≤ (H:ℝ) := by exact_mod_cast h₃
    linarith only [h₀,mul_le_mul_of_nonneg_right (show b ≤ 1/216 from min_le_right ..)
      (Nat.cast_nonneg (α := ℝ) H)]
  constructor <;> linarith only [hx.1,hx.2,he,show 0 ≤ b*H*n by unfold b; positivity]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.balancedTwoLaw_of_orbit
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.mersenneHeightLaw_of_orbit
