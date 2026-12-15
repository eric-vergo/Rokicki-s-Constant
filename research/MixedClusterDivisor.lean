/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedClusterRatio

/-! # Prime-specific lower bound for the common doubling period -/

open Filter Real
namespace RokickiConstant.MixedPower

theorem exclude_cell_period (h : Stammer.proportionalGridLaw) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ n q : ℕ, n ≤ C*k → 0 < q → ∀ z : ℤ,
    |q*(2:ℝ)^n*rokickiConstant-z| ≤ 1/(2:ℝ)^(5*k) →
    ∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD q] → k < P^7 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (shift_grid h (1/(C+1)) (by positivity))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with k hk hk' n q hn hq z hz P hp ho
  by_contra! hsmall
  have hlo := hN (n+k) (by omega) q hq (Or.inr ⟨P,hp,by omega,ho⟩) (2^k*z)
  have hscale : 1/(C+1:ℝ) * ↑(n+k) ≤ k := by
    rw [one_div,inv_mul_le_iff₀ (by positivity),Nat.cast_add]
    linarith [show (n:ℝ) ≤ C*k by exact_mod_cast hn]
  have hpow : (2:ℝ)^(1/(C+1:ℝ) * ↑(n+k)) ≤ (2:ℝ)^k := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) hscale
  have hlow := (one_div_le_one_div_of_le (by positivity) hpow).trans hlo
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add,
    show (q:ℝ) * (2^n * 2^k) * rokickiConstant - 2^k*z =
      2^k * (q * 2^n * rokickiConstant - z) by ring,
    abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^k)] at hlow
  have hbad := hlow.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add] at hbad
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (show k+k < 5*k by omega)).not_ge hbad

theorem mixedDivisor_of_grid (h : Stammer.proportionalGridLaw) : mixedDivisorLaw := by
  intro C
  filter_upwards [exclude_cell_period h C,eventually_gt_atTop 0] with k hk hk' n m d a b r hn h₀ hr ha hab
  obtain ⟨q,hq,⟨z,hz⟩,hall⟩ := cell_ratio hk' h₀ ha hab
  have h₂ : q.Coprime 2 := by
    rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
    intro hd
    have hd' := ((hall a b hab).dvd_iff hd).mp (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)
    exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd')
  refine ⟨q,hq,h₂,hk n q hn hq z hz,fun i j hij ↦ ⟨?_,hall i j hij⟩⟩
  by_cases hj : j = 0
  · simp [hj]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd]
  intro h₃
  by_cases hd : d = 0
  · have h' := ((hall i j hij).dvd_iff h₃).mpr (dvd_pow_self _ hj)
    rw [hd,pow_zero,mul_one] at h'
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h')
  · have h' := ((hall r 0 hr).dvd_iff h₃).mp (dvd_mul_of_dvd_right (dvd_pow_self _ hd) _)
    simp at h'

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedDivisor_of_grid
