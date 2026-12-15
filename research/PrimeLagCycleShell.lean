/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCycleWeightTargets
import research.PrimeLagCycle
import research.PrimeLagScale

/-! # Two-lag weighted counts via the shell progression error -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

theorem alternatingLaw_proof : alternatingLaw := by
  intro b n
  have h₁ : hits (fun i ↦ i % 2) b n 1 = 0 := by
    unfold hits
    rw [card_eq_zero,filter_eq_empty_iff]
    intro i hi
    dsimp
    omega
  have h₂ : hits (fun i ↦ i % 2) b n 2 = n-2 := by
    unfold hits
    rw [filter_true_of_mem (by intro i hi; dsimp; omega),Nat.card_Ico]
    omega
  rw [h₁,h₂,mul_zero,zero_add]

private theorem weighted_matches {n d e : ℕ} (hd : 0 < d) (he : 0 < e) (ho : opposite d e) :
    (Nat.gcd d e : ℝ) * n ≤ (e:ℝ) * lagMatches n d + (d:ℝ) * lagMatches n e +
      Nat.gcd d e * ((d:ℝ)+e) := by
  have h := finiteLaw_proof rokickiDigit rokickiDigit_le_one n n d e hd he ho
  dsimp only [hits] at h
  rw [← two_mul n] at h
  have hu : n ≤ n + Nat.gcd d e - (d+e) + (d+e) := by omega
  have hv := Nat.mul_le_mul_left (Nat.gcd d e) hu
  rw [mul_add] at hv
  unfold lagMatches
  exact_mod_cast hv.trans (Nat.add_le_add_right h _)

private theorem absorb {G L V N X Y d e p q η : ℝ} (hg : 1 ≤ G)
    (hgd : G ≤ d) (hd : d ≤ L) (he : e ≤ L) (he₀ : 0 ≤ e) (hv : 0 ≤ V)
    (he' : 0 ≤ η*N)
    (hs : 2*(L*V) + 2*(L*L) ≤ η*N)
    (h : G*N ≤ e*X + d*Y + G*(d+e))
    (hx : X ≤ 2*p + 2*V + d) (hy : Y ≤ 2*q + 2*V + e) :
    (1/2-η)*G*N ≤ e*p + d*q := by
  have hg₀ := zero_le_one.trans hg
  have hd₀ := hg₀.trans hgd
  have hL := hd₀.trans hd
  have ha : e*(2*V+d) + d*(2*V+e) + G*(d+e) ≤
      L*(2*V+L) + L*(2*V+L) + L*(L+L) := by
    have hgl := hgd.trans hd
    gcongr
  linarith only [h,ha,hs,mul_le_mul_of_nonneg_left hx he₀,mul_le_mul_of_nonneg_left hy hd₀,
    mul_le_mul_of_nonneg_right hg he']

theorem shell_of_progressions (hb : lagProgressions) {η : ℝ} (hη : 0 < η) :
    weighted lagCount (1/2-η) := by
  obtain ⟨V,hv,hs⟩ := hb
  intro A ha
  let B := ⌈A⌉₊
  have hz := ((hs B).const_mul 2).add ((log_power_small (B+B)).const_mul 2)
  simp only [mul_zero,add_zero] at hz
  filter_upwards [hz.eventually_le_const hη,hv,log_top.eventually_ge_atTop 1,log_power_le B,
    cutoff_top.eventually_ge_atTop 4,eventually_gt_atTop 0]
    with n ht hq hl hn hr hn₀ d e hd he hd' he' ho a b ha' hb'
  have hL : (log n)^A ≤ (log n)^B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil _)
  have hx := balance hr (by exact_mod_cast hd'.trans (hL.trans hn) : d ≤ n) ha' hq
  have hy := balance hr (by exact_mod_cast he'.trans (hL.trans hn) : e ≤ n) hb' hq
  have hv' : 0 ≤ V n := by
    obtain ⟨E,hE,_,h⟩ := hq
    exact (sum_nonneg fun _ _ ↦ hE _).trans h
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),pow_add] at ht
  exact absorb (by exact_mod_cast Nat.gcd_pos_of_pos_left e hd)
    (by exact_mod_cast Nat.gcd_le_left e hd)
    (hd'.trans hL) (he'.trans hL) (Nat.cast_nonneg _) hv' (by positivity) ht
    (weighted_matches hd he ho) hx hy

end RokickiConstant.MarkedMoments.Lag.Cycle
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.alternatingLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.shell_of_progressions
