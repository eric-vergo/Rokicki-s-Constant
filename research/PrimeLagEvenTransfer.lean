/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagEvenTransferTargets
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! # Even-power weighted Jensen inequality and prime-lag transfer -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem weighted_even (s : Finset ℕ) (F T : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (hF : ∀ x ∈ s, 0 ≤ F x) :
    (∑ x ∈ s, F x * |T x|)^(2*r) ≤
      (∑ x ∈ s, F x)^(2*r-1) * ∑ x ∈ s, F x * T x ^ (2*r) := by
  rcases (sum_nonneg hF).eq_or_lt with h|h
  · have hz := (sum_eq_zero_iff_of_nonneg hF).mp h.symm
    rw [sum_eq_zero (fun i hi ↦ by rw [hz i hi,zero_mul]),← h,
      zero_pow (by omega : 2*r ≠ 0),zero_pow (by omega : 2*r-1 ≠ 0),zero_mul]
  have ht := (convexOn_pow (𝕜 := ℝ) (2*r)).map_centerMass_le (p := fun i ↦ |T i|) hF h
    (fun i _ ↦ Set.mem_Ici.mpr (abs_nonneg (T i)))
  have he (x : ℝ) : |x|^(2*r) = x^(2*r) := by rw [pow_mul,sq_abs,← pow_mul]
  simp only [centerMass,smul_eq_mul,Function.comp_apply,he,mul_pow,inv_pow] at ht
  rw [inv_mul_le_iff₀ (by positivity),← mul_assoc] at ht
  rw [pow_sub₀ _ h.ne' (by omega),pow_one]
  exact ht

private theorem normalize {N H d M κ C : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hN : 0 < N) (hH : 0 < H) (hd : 0 ≤ d) (hM : 0 ≤ M) (hk : 0 < κ) (hc : 0 < C)
    (h : (κ*H*N/4)^(2*r) ≤ (H*M)^(2*r-1) * (C*d^(2*r)*H*N)) :
    min 1 ((κ/4)^(2*r)/C) * N ≤ d^((2*(r:ℝ))/(2*r-1)) * M := by
  let K := 2*r-1
  have hK : 0 < K := by unfold K; omega
  have he : K+1 = 2*r := by unfold K; omega
  have hu : min 1 ((κ/4)^(2*r)/C)^K ≤ (κ/4)^(2*r)/C :=
    (pow_le_of_le_one (by positivity) (min_le_left _ _) hK.ne').trans (min_le_right _ _)
  have hr' : 0 < 2*(r:ℝ)-1 := by
    have : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    linarith
  have hk' : (K:ℝ) = 2*(r:ℝ)-1 := by unfold K; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hK.ne').mp
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hd,hk',div_mul_cancel₀ _ hr'.ne',
    show 2*(r:ℝ) = ((2*r:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hc]
  apply le_of_mul_le_mul_left _ (show 0 < H^(2*r)*N by positivity)
  rw [show κ*H*N/4 = κ/4*H*N by ring,mul_pow,mul_pow,mul_pow] at h
  change (κ/4)^(2*r) * H^(2*r) * N^(2*r) ≤ H^K * M^K * (C*d^(2*r)*H*N) at h
  rw [← he,pow_succ H] at h ⊢
  rw [pow_succ N] at h
  linarith only [h]

theorem evenTransferLaw_proof : evenTransferLaw := by
  intro r hr n H d T κ C hk hc hh hn hb hp hm
  have hs : κ * H * n / 4 ≤
      ∑ x ∈ range (oddPrime (2*n) + H), charge n H d x * |T x| := by
    linarith only [hb,hp,four_bound n H d T]
  have h := weighted_even (range (oddPrime (2*n)+H)) (charge n H d) T r hr
    (fun _ _ ↦ by unfold charge; positivity)
  rw [charge_sum] at h
  have hv : ∑ x ∈ range (oddPrime (2*n)+H), charge n H d x * T x^(2*r) ≤
      weightedEven r n H T := by
    refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (charge_le n H d x) ?_
    rw [pow_mul]
    positivity
  exact normalize hr (by positivity) (by positivity) (by positivity) (by positivity) hk hc
    ((pow_le_pow_left₀ (by positivity) hs _).trans
      (h.trans (mul_le_mul_of_nonneg_left (hv.trans hm) (by positivity))))

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.evenTransferLaw_proof
