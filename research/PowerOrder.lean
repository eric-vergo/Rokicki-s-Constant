/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerOrderTargets
import research.ShellScale
import RokickiConstant.General.ErdosPrimeSeries

/-! # From matched digit blocks to every positive doubling period -/

open Filter Real
namespace RokickiConstant.Stammer

private theorem grid_period {a : ℤ} {n q P : ℕ}
    (hq : 1 < q) (hodd : q.Coprime 2) (ha : q.Coprime a.natAbs)
    (hclose : |rokickiConstant - (a : ℝ) / ((2 : ℝ) ^ n * q)| < 1 / ((2 : ℝ) ^ n * q)^2)
    (hp : 0 < P) (hmod : 2^P ≡ 1 [MOD q]) :
    ∀ i : ℕ, i + P < n → rokickiDigit (n+i+P) = rokickiDigit (n+i) := by
  have hlen : n ≤ Nat.log 2 (2^n*q) :=
    (Nat.le_log_iff_pow_le (by decide) (by positivity)).mpr
      (Nat.le_mul_of_pos_right _ (by omega))
  have hm := rootGridPrefixLaw_proof a n q hq hodd ha hclose
  intro i hi
  rw [Nat.add_assoc, hm (i+P) (hi.trans_le hlen), hm i (by omega),
    rootGridPeriodLaw_proof a q P (by omega) hp hmod]

private theorem log_bound {n q D : ℕ} (hq : 0 < q) (hf : 2^n * q = D) :
    (n : ℝ) * log 2 ≤ log D ∧ log D ≤ n + log q := by
  have h : (2 : ℝ)^n * q = D := by exact_mod_cast hf
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [← h, log_mul (by positivity) (by positivity), log_pow]
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  constructor
  · linarith [log_nonneg hq']
  · linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n)]

private theorem log_prime_upper {n D : ℕ} (hn : (n : ℝ) * log 2 ≤ log D)
    (hd : 16 ≤ log D) : log (oddPrime n) ≤ 4 * log (log D) := by
  have hl : (1 : ℝ) / 2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have ht : (n : ℝ) + 4 ≤ 3 * log D := by
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]
  have hs : (oddPrime n : ℝ) ≤ log D ^ 4 := by
    refine (ErdosPrimeSeries.oddPrime_le_sq n).trans ?_
    have h₁ := pow_le_pow_left₀ (by positivity) ht 2
    have h₂ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hd 2) (sq_nonneg (log D))
    linarith [sq_nonneg (log D)]
  have hv := log_le_log (by exact_mod_cast oddPrime_pos n) hs
  rw [log_pow] at hv
  norm_num at hv
  exact hv

private theorem log_order {q P : ℕ} (hq : 0 < q) (hp : 0 < P) (hm : 2^P ≡ 1 [MOD q]) :
    log q ≤ P := by
  have hpow : 1 < (2 : ℕ)^P := one_lt_pow₀ (by decide) hp.ne'
  have hd := (Nat.modEq_iff_dvd' hpow.le).mp hm.symm
  have hq' : q ≤ 2^P := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  have hl := log_le_log (by exact_mod_cast hq : (0 : ℝ) < q)
    (show (q : ℝ) ≤ (2 : ℝ)^P by exact_mod_cast hq')
  rw [log_pow] at hl
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg P)]

private theorem sixth_mono {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (h : X ≤ 2*Y) :
    X ^ (1/6 : ℝ) ≤ 2 * Y ^ (1/6 : ℝ) := by
  refine (rpow_le_rpow hx h (by norm_num : (0 : ℝ) ≤ 1/6)).trans ?_
  rw [mul_rpow (by norm_num) hy]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) (by positivity)

theorem powerOrder_of_digit (h : powerDigitLaw) : powerOrderLaw := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.and eventually_no_dyadic)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨512 * 4^8, by positivity, ?_⟩
  filter_upwards [ht.eventually_ge_atTop 16, (tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually_ge_atTop (2 * K), eventually_gt_atTop 0] with D hD hL hk hbig a ha hclose
  change 2 * (K : ℝ) ≤ log D at hk
  change 16 ≤ log D at hD
  change 1 ≤ log (log D) at hL
  let q := ordCompl[2] D
  let n := D.factorization 2
  have hf : 2 ^ n * q = D := Nat.ordProj_mul_ordCompl_eq_self D 2
  have hf' : (2 : ℝ)^n * q = D := by exact_mod_cast hf
  have hq : 0 < q := Nat.pos_of_ne_zero fun he ↦ by rw [he, mul_zero] at hf; omega
  have hodd : q.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two (by omega : D ≠ 0)).symm
  obtain ⟨hl,hu⟩ := log_bound hq hf
  have hq1 : 1 < q := by
    by_contra! hq'
    have hn : K ≤ n := by
      rw [show q = 1 by omega, Nat.cast_one, log_one] at hu
      exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) K] : (K : ℝ) ≤ n)
    rw [← hf', show q = 1 by omega, Nat.cast_one, mul_one] at hclose
    exact ((hK n hn).2 a).not_ge hclose.le
  refine ⟨hq1, ?_⟩
  intro P hp hm
  have hlog := log_order hq hp hm
  have hc : log D ≤ (n : ℝ) + P := by linarith
  by_cases hpn : P ≤ n
  · have hn : K ≤ n := by
      exact_mod_cast (by linarith only [show (P : ℝ) ≤ n by exact_mod_cast hpn, hk, hc] : (K : ℝ) ≤ n)
    rw [← hf'] at hclose
    have hmatch := grid_period hq1 hodd
      (ha.symm.coprime_dvd_right (Nat.ordCompl_dvd D 2)).symm hclose hp hm
    have hper := (hK n hn).1 P hp hmatch
    have hpn' : (P : ℝ) ≤ oddPrime n :=
      Nat.cast_le.mpr (hpn.trans (oddPrime_strictMono.id_le n))
    have hv : log D ≤ 2 * (oddPrime n : ℝ) := by
      have hnx : (n : ℝ) ≤ oddPrime n := Nat.cast_le.mpr (oddPrime_strictMono.id_le n)
      linarith only [hnx,hpn',hc]
    have ht' := pow_le_pow_left₀ (log_nonneg (by exact_mod_cast oddPrime_pos n))
      (log_prime_upper hl hD) 8
    refine (sixth_mono (by linarith) (by positivity) hv).trans ?_
    linarith only [hper, mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg P)]
  · have hn' : (n : ℝ) ≤ P := Nat.cast_le.mpr (by omega)
    have hv := rpow_le_self_of_one_le (by linarith : 1 ≤ log D)
      (by norm_num : (1/6 : ℝ) ≤ 1)
    have hl' := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n := 8)) (Nat.cast_nonneg P)
    linarith [Nat.cast_nonneg (α := ℝ) P]

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.powerOrder_of_digit
