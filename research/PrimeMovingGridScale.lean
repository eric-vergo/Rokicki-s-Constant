/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMovingGridTargets

/-! # Small doubling periods on the entire upper half of a scale -/

open Filter Real Topology
namespace RokickiConstant.MarkedMoments.Lag.MovingGrid

private theorem cutoff {α C : ℝ} (hp : 0 < α) (hq : α < 1/6) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, (P:ℝ) ≤ (2*n:ℝ)^α →
      C * log (oddPrime n)^8 * P < (oddPrime n : ℝ) ^ (1/6 : ℝ) := by
  have hs := ((isLittleO_log_rpow_rpow_atTop ((8:ℕ):ℝ)
    (sub_pos.mpr hq)).tendsto_div_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp oddPrime_strictMono.tendsto_atTop)).const_mul
      (C*2^α)
  rw [mul_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn P hP
  let X : ℝ := oddPrime n
  have hx : 0 < X := by unfold X; exact_mod_cast oddPrime_pos n
  have hnx : (n:ℝ) ≤ X := by unfold X; exact_mod_cast oddPrime_strictMono.id_le n
  change C*2^α*(log X ^ ((8:ℕ):ℝ) / X^(1/6-α)) < 1 at hn
  rw [rpow_natCast,← mul_div_assoc,div_lt_one (by positivity)] at hn
  have h₁ : (P:ℝ) ≤ 2^α * X^α := by
    rw [← mul_rpow (by norm_num) hx.le]
    exact hP.trans (rpow_le_rpow (by positivity) (by gcongr) hp.le)
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C * log X^8)).trans_lt ?_
  rw [show C * log X^8 * (2^α * X^α) = C*2^α*log X^8 * X^α by ring]
  refine (mul_lt_mul_of_pos_right hn (by positivity : 0 < X^α)).trans_eq ?_
  rw [← rpow_add hx,sub_add_cancel]

theorem grid_window (h : Stammer.proportionalGridLaw) {δ α : ℝ}
    (hp : 0 < α) (hq : α < 1/6) (hd : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ n A P : ℕ, n ≤ J → J ≤ 2*n → 0 < A → 0 < P →
      2^P ≡ 1 [MOD A] → (P:ℝ) ≤ (J:ℝ)^α →
      ∀ z : ℤ, 1/(2:ℝ)^(⌊δ*J⌋₊+1) ≤ |A*(2:ℝ)^n*rokickiConstant-z| := by
  obtain ⟨C,hC,hs⟩ := h δ hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.and (cutoff hp hq hC))
  filter_upwards [eventually_ge_atTop (2*N)] with J hJ n A P hn hj hA hP hm ht z
  obtain ⟨hu,hv⟩ := hN n (by omega)
  have hb : (P:ℝ) ≤ (2*n:ℝ)^α :=
    ht.trans (rpow_le_rpow (by positivity) (by exact_mod_cast hj) hp.le)
  refine le_trans ?_ (hu A P hA hP hm (hv P hb) z)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
    ((Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hd.le)).trans (by omega)))

theorem period_size {δ α : ℝ} (hq : α < 1/6) (hd : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ A P : ℕ, 0 < P → 2^P ≡ 1 [MOD A] →
      (P:ℝ) ≤ (J:ℝ)^α → A ≤ 2^(⌊δ*J⌋₊+1) := by
  have ht := (tendsto_rpow_atTop (show 0 < 1-α by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (1/δ),eventually_gt_atTop 0] with J hj hj₀ A P hp hm hu
  change 1/δ ≤ (J:ℝ)^(1-α) at hj
  have hl : (1:ℝ) ≤ δ*(J:ℝ)^(1-α) := by linarith only [(div_le_iff₀ hd).mp hj]
  have hP : P ≤ ⌊δ*J⌋₊ := by
    apply Nat.le_floor
    refine hu.trans ?_
    have hh := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (J:ℝ)^α)
    rwa [one_mul,mul_assoc,← rpow_add (by positivity : (0:ℝ) < J),sub_add_cancel,rpow_one] at hh
  have hpow : (1:ℕ) < 2^P := one_lt_pow₀ (by decide) hp.ne'
  have hdv := Nat.le_of_dvd (by omega : 0 < 2^P-1) ((Nat.modEq_iff_dvd' hpow.le).mp hm.symm)
  exact hdv.trans ((Nat.sub_le ..).trans (pow_le_pow_right₀ (by decide) (by omega)))

end RokickiConstant.MarkedMoments.Lag.MovingGrid

#print axioms RokickiConstant.MarkedMoments.Lag.MovingGrid.grid_window
#print axioms RokickiConstant.MarkedMoments.Lag.MovingGrid.period_size
