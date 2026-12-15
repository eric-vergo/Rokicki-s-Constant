/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPowerBridgeTargets

/-! # Truncation at a threshold adapted to the available moment -/

open Finset Real
namespace RokickiConstant.MarkedMoments

theorem lagPowerCap_proof : lagPowerCap := by
  intro s D M F d T k hd ht hs
  rw [show T^k * s.card * d^2 = ∑ _i ∈ s, T^k * d^2 by
        rw [sum_const, nsmul_eq_mul]; ring,
      mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨hf,hm,hf'⟩ := hs i hi
  have hm' := (abs_nonneg _).trans hm
  rw [← sq_abs]
  rcases le_total (M i) T with h | h
  · have h₁ : |D i| ^ 2 ≤ d^2 + 2*T*F i := by
      rcases le_total (|D i|) d with h' | h'
      · nlinarith [abs_nonneg (D i)]
      nlinarith [mul_le_mul (show |D i| - d ≤ F i by linarith)
        (show |D i| + d ≤ 2*T by linarith) (by positivity) hf]
    refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg ht.le k)).trans ?_
    linarith only [pow_nonneg hm' (k+2)]
  · rw [pow_add]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact mul_le_mul (pow_le_pow_left₀ ht.le h k)
      (pow_le_pow_left₀ (abs_nonneg _) hm 2) (sq_nonneg _) (pow_nonneg hm' _)

namespace Lag

/-- The moment order k+2 needs kε ≥ 2. The threshold constant absorbs
the higher-moment constant uniformly for every d ≥ 1. -/
theorem threshold_bound {C ε : ℝ} {k d : ℕ} (hc : 0 < C) (hd : 0 < d)
    (hk : 0 < k) (he : 2 ≤ (k:ℝ)*ε) :
    16*C*(d:ℝ)^(2*(k+1)) ≤ ((1+16*C)*(d:ℝ)^(2+ε))^k := by
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (by linarith only [hc]) hk.ne')
  · rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) ?_
    push_cast
    linarith only [he]

theorem count_of_energy (n H d k : ℕ) {T : ℝ} (ht : 0 < T) (hh : 0 < H)
    (hbase : ((oddPrime (2*n):ℝ) + H) * d^2 ≤ H * (n:ℝ) / 16)
    (hhigh : ∑ x ∈ range (oddPrime (2*n) + H), ((window n H x).card : ℝ)^(k+2) ≤
      T^k * (H*n:ℝ) / 16)
    (he : (H:ℝ) * n / 4 ≤ shellEnergy n H) :
    (n:ℝ) ≤ 16 * T * lagMatches n d := by
  have h := lagPowerCap_proof (range (oddPrime (2*n) + H)) (shellLead n H)
    (fun x ↦ (window n H x).card) (charge n H d) d T k (Nat.cast_nonneg _) ht
    (fun x _ ↦ ⟨by unfold charge; positivity, by rw [lead_eq]; exact abs_race_sum _,
      lead_bound n H d x⟩)
  rw [card_range, Nat.cast_add, charge_sum] at h
  apply le_of_mul_le_mul_left _ (show 0 < T^k * H by positivity)
  unfold shellEnergy at he
  linarith only [h,hhigh,mul_le_mul_of_nonneg_left hbase (pow_nonneg ht.le k),
    mul_le_mul_of_nonneg_left he (pow_nonneg ht.le k)]

end Lag
end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.lagPowerCap_proof
