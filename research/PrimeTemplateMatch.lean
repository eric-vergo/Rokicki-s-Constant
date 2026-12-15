/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateSignedTargets
import research.RootGridPrefix

/-! # A nonconstant rational grid fixes each protected bit -/

open Real
namespace RokickiConstant.MarkedMoments.Lag.Template
open Stammer

theorem protected_bit {t q P n i : ℕ} {u C : ℤ} {z : ℝ} (hp : 0 < P) (ht : t ≤ i)
    (hi : i < 2*n) (hq : 0 < q) (hm : 2^P ≡ 1 [MOD q]) (hu : ¬ q ∣ u.natAbs)
    (hc : |(2:ℝ)^i * z - C| ≤ 1 / 2^(P+2))
    (he : |rokickiConstant - ((u:ℝ) / (2^t*q) + z)| ≤ 1 / 2^(2*n+P+1)) :
    rokickiDigit i = rootGridDigit u (2^t*q) i := by
  have h₂ : q.Coprime 2 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ'] at hm
    exact (Nat.coprime_of_mul_modEq_one _ hm).symm
  have hq' : q < 2^P := by
    have hpow : 1 < (2:ℕ)^P := one_lt_pow₀ (by decide) hp.ne'
    have hd := (Nat.modEq_iff_dvd' hpow.le).mp hm.symm
    have := Nat.le_of_dvd (by omega) hd
    omega
  let a := (2:ℤ)^(i-t) * u + q*C
  have ha : ¬ q ∣ a.natAbs := by
    intro h
    have hv : (q:ℤ) ∣ (2:ℤ)^(i-t)*u :=
      (dvd_add_left (dvd_mul_right (q:ℤ) C)).mp (Int.natCast_dvd.mpr h)
    have hd := Int.natAbs_dvd_natAbs.mpr hv
    norm_num [Int.natAbs_mul,Int.natAbs_pow] at hd
    exact hu ((h₂.pow_right _).dvd_of_dvd_mul_left hd)
  let y := (u:ℝ) / (2^t*q)
  have hgrid : (2:ℝ)^i * y + C = a / (q:ℝ) := by
    unfold a y
    push_cast
    rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) ht]
    field_simp
  have hδ : |(2:ℝ)^i * (rokickiConstant - (y+z))| ≤ 1/2^(P+2) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hx : q * (2:ℝ)^i * rokickiConstant - a =
      q * (2^i * (rokickiConstant - (y+z)) + (2^i*z-C)) := by
    have ha' := (eq_div_iff (by positivity : (q:ℝ) ≠ 0)).mp hgrid
    linarith only [ha']
  have hr : |q * (2:ℝ)^i * rokickiConstant - a| < 1/2^1 := by
    rw [hx,abs_mul,abs_of_pos (by positivity : (0:ℝ) < q)]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hδ hc))
      (by positivity)).trans_lt ?_
    rw [pow_add]
    have hs : (q:ℝ) < 2^P := by exact_mod_cast hq'
    field_simp
    linarith
  have hb := rootGrid_prefix_of_scaled_error hq h₂ ha hr 0 (by decide)
  have hid : (2:ℝ)^(0+1) * (a / (q:ℝ)) = (2:ℝ)^(i+1) * y + ((2*C:ℤ):ℝ) := by
    rw [← hgrid,pow_succ]
    push_cast
    ring
  rw [Nat.add_zero] at hb
  rw [hb]
  unfold rootGridDigit
  rw [hid,Int.floor_add_intCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp [Int.add_emod,y]

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.protected_bit
