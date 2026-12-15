/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMultipleValuation

/-! # Large divisors of 2^J ± 1, including a full-order family -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower

theorem smallMultiplierLaw_proof : smallMultiplierLaw := by
  intro ε hε
  filter_upwards [multiplierLaw_proof ε hε] with J hj b D hb hd he
  have hp : 0 < D := hb.trans_le hd
  refine hj b D hb hp ?_ he
  refine le_trans (by exact_mod_cast hd : (b:ℝ) ≤ D) ?_
  exact Real.self_le_rpow_of_one_le (by exact_mod_cast hp) (by
    have : 0 < min (1/16:ℝ) (ε/32) := by positivity
    linarith)

theorem divisorLaw_proof : divisorLaw := by
  intro ε hε
  filter_upwards [smallMultiplierLaw_proof ε hε] with J hj b D hb hd he
  apply hj b D hb hd
  refine le_trans ?_ (Real.one_le_rpow (by norm_num) (by positivity))
  rw [abs_le]
  rcases he with he | he
  · have h : (b:ℝ)*D + 1 = 2^J := by exact_mod_cast he
    constructor <;> linarith
  · have h : (b:ℝ)*D = 2^J + 1 := by exact_mod_cast he
    constructor <;> linarith

private theorem order_third {D J : ℕ} (hd : 5 ≤ D) (he : 3*D+1 = 2^J) :
    2^J ≡ 1 [MOD D] ∧ ∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD D] → J ≤ P := by
  have hj : 2^J ≡ 1 [MOD D] := by
    rw [← he]
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ 3*D+1)).mpr
      (by rw [Nat.add_sub_cancel]; exact dvd_mul_left _ _) |>.symm
  refine ⟨hj,?_⟩
  intro P hp hm
  have hpow : 1 < (2:ℕ)^P := one_lt_pow₀ (by decide) hp.ne'
  have hdiv := (Nat.modEq_iff_dvd' hpow.le).mp hm.symm
  have hl := Nat.le_of_dvd (by omega : 0 < 2^P-1) hdiv
  by_contra! h
  by_cases hh : P+1 = J
  · have hr : 2^J ≡ 2 [MOD D] := by
      rw [← hh,pow_succ]
      simpa using hm.mul_right 2
    have h₁ := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp (hj.symm.trans hr)
    have := Nat.le_of_dvd (by decide : 0 < 2-1) h₁
    omega
  · have hu : (2:ℕ)^(P+2) ≤ 2^J := pow_le_pow_right₀ (by decide) (by omega)
    rw [pow_add] at hu
    omega

theorem thirdsLaw_proof : thirdsLaw := by
  intro ε hε
  filter_upwards [divisorLaw_proof ε hε,eventually_ge_atTop 4] with J hj hJ h D
  have hp : 16 ≤ (2:ℕ)^J := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hJ
  have hm : 2^J ≡ 1 [MOD 3] := by
    obtain ⟨r,hr⟩ := h.two_dvd
    rw [hr,pow_mul]
    simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow r
  have he : 3*D+1 = 2^J := by
    have hd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^J)).mp hm.symm
    unfold D
    rw [Nat.mul_div_cancel' hd]
    omega
  have h₀ : 5 ≤ D := by omega
  obtain ⟨hm₁,hm₂⟩ := order_third h₀ he
  exact ⟨he,by omega,by omega,hm₁,hm₂,hj 3 D (by decide) (by omega) (.inl he)⟩

end RokickiConstant.MarkedMoments.Lag.NearPower

#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.smallMultiplierLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.divisorLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.thirdsLaw_proof
