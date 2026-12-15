/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformFamily
import research.PrimeSwitchUniformNegation
import research.PrimeSwitchUniformBiasTargets
import research.PrimeLagScale

/-! # Positive density for fixed lags and two nontrivial slopes -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private theorem dense_of_shell {y : ℝ} {h : ℕ} {c W : ℝ} (hc : 0 < c) (hW : 0 < W)
    (ht : ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, a ≤ 1 → c*n ≤ W*count y n n h a) :
    denseAt y h := by
  refine ⟨c/3/W,by positivity,?_⟩
  have hu : Tendsto (fun N : ℕ ↦ N/2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [ht,hu.eventually ht,eventually_ge_atTop 2] with n hn hn' h₂ a ha
  rw [div_mul_eq_mul_div,div_le_iff₀ hW,div_le_iff₀ hW]
  have h₁ : count y (n/2) (n/2) h a ≤ count y 0 n h a := by
    refine card_le_card (filter_subset_filter _ ?_)
    intro i hi
    have := mem_Ico.mp hi
    exact mem_Ico.mpr (by omega)
  have he : (n:ℝ) ≤ 3*((n/2:ℕ):ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  constructor
  · linarith only [hn a ha,show 0 ≤ c*n by positivity]
  linarith only [hn' a ha,mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) hW.le]

theorem dense_orbit (ho : orbitSwitchLaw) {H p h : ℕ} (hH : 2 ≤ H) (hp : 0 < p)
    (hh : 0 < h) (hd : p*(2^h-1) ∣ 2^H-1) :
    denseAt (p*(rokickiConstant - 1/((2:ℝ)^H-1)^2)) h := by
  obtain ⟨c,hc,ht⟩ := ho 1 zero_lt_one
  let P := H*(2^H-1)
  have hP : 0 < P := Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
  apply dense_of_shell (W := (P:ℝ)^(2+(1:ℝ))) hc (by positivity)
  filter_upwards [ht 1 zero_le_one,log_top.eventually_ge_atTop (P:ℝ)] with n hn hl a ha
  have hx := hn H p h hH hp hh (by rw [Real.rpow_one]; exact hl) hd a ha
  simpa only [Nat.cast_sub Nat.one_le_two_pow,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
    P,Nat.cast_mul] using hx

theorem concreteLaw_of_uniform (ht : uniformLaw) : concreteLaw := by
  have ho := orbitSwitchLaw_of_uniform ht
  refine ⟨?_,?_,fun H h hH hh hd ↦ ?_⟩
  · have he := dense_orbit ho (H := 3) (p := 7) (h := 1) (by decide) (by decide)
      (by decide) (by decide)
    convert he using 1
    push_cast
    ring
  · obtain ⟨c,hc,hs⟩ := ht 1 zero_lt_one
    apply dense_of_shell (W := (6:ℝ)^(2+(1:ℝ))) hc (by positivity)
    filter_upwards [hs 1 zero_le_one,log_top.eventually_ge_atTop 6] with n hn hl a ha
    have hw := negatingWeightLaw_proof 3 3 3 (by decide) (by decide) (by decide)
      (by decide) 1 (by decide)
    have hx := hn 6 (by decide) (by simpa using hl) 3 3 1 1 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) 1 (by decide) hw
      (3*rokickiConstant-1/3) (by push_cast;ring) a ha
    simpa only [Nat.cast_ofNat] using hx
  · simpa using dense_orbit ho (p := 1) hH (by decide) hh (by
      rw [one_mul]
      exact Nat.pow_sub_one_dvd_pow_sub_one 2 hd)

theorem sevenWeightLaw_proof : sevenWeightLaw := by
  refine ⟨orbitWeightLaw_proof 3 7 (by decide) (by decide) (by decide),?_⟩
  have hg (k : ℕ) : rootGridDigit 1 49 k = (((2:ℤ)^(k+1)/49)%2).toNat := by
    have hx : (2:ℝ)^(k+1)*((1:ℤ)/((49:ℕ):ℝ)) = (2:ℝ)^(k+1)/((49:ℕ):ℝ) := by
      push_cast
      ring
    unfold rootGridDigit
    rw [hx,Int.floor_div_natCast]
    rw [show (2:ℝ)^(k+1) = Int.cast (R := ℝ) ((2:ℤ)^(k+1)) by push_cast; rfl,Int.floor_intCast]
    rfl
  simp_rw [hg]
  decide

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.dense_orbit
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.concreteLaw_of_uniform
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.sevenWeightLaw_proof
