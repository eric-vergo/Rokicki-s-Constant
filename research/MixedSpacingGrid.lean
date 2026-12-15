/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PowerGridTargets

/-! # Uniform separation for small multipliers of either parity -/

open Filter Real Topology
namespace RokickiConstant.MixedPower

private theorem order_window (C : ℝ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, P^7 ≤ n →
      C * log (oddPrime n)^8 * P < (oddPrime n : ℝ) ^ (1/6 : ℝ) := by
  have h := ((isLittleO_log_rpow_rpow_atTop ((8:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/42)).tendsto_div_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp oddPrime_strictMono.tendsto_atTop)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn P hP
  let x : ℝ := oddPrime n
  have hx : 0 < x := by unfold x; exact_mod_cast oddPrime_pos n
  change C * (log x ^ ((8:ℕ):ℝ) / x ^ (1/42:ℝ)) < 1 at hn
  rw [rpow_natCast,← mul_div_assoc,div_lt_one (by positivity)] at hn
  have hp : (P:ℝ)^7 ≤ x := by unfold x; exact_mod_cast hP.trans (oddPrime_strictMono.id_le n)
  have hq : (P:ℝ) ≤ x^(1/7:ℝ) := by
    have hh := rpow_le_rpow (by positivity) hp (by positivity : (0:ℝ) ≤ ((7:ℕ):ℝ)⁻¹)
    rw [pow_rpow_inv_natCast (Nat.cast_nonneg P) (by decide)] at hh
    simpa [one_div] using hh
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ C * log x ^ 8)).trans_lt ?_
  refine (mul_lt_mul_of_pos_right hn (by positivity : 0 < x^(1/7:ℝ))).trans_eq ?_
  rw [← rpow_add hx,show (1/42:ℝ)+1/7 = 1/6 by norm_num]

theorem shift_grid (h : Stammer.proportionalGridLaw) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → (q^7 ≤ n ∨ ∃ P : ℕ, 0 < P ∧
      P^7 ≤ n ∧ 2^P ≡ 1 [MOD q]) → ∀ a : ℤ,
      1 / (2:ℝ)^(δ*n) ≤ |q * (2:ℝ)^n * rokickiConstant - a| := by
  obtain ⟨C,hc,hh⟩ := h (δ/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.and (order_window C hc))
  filter_upwards [eventually_ge_atTop N] with n hn q hq hs a
  obtain ⟨k,r,P,hk,hr,hP,hm,hq',he⟩ :
      ∃ k r P : ℕ, k ≤ n ∧ 0 < r ∧ 0 < P ∧ 2^P ≡ 1 [MOD r] ∧
        2^k*r = q ∧ P^7 ≤ n := by
    rcases hs with hs|⟨P,hP,hp,hm⟩
    · let r := ordCompl[2] q
      let k := q.factorization 2
      have hf : 2^k * r = q := Nat.ordProj_mul_ordCompl_eq_self q 2
      have hr : 0 < r := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hf; omega)
      have h₁ : q ≤ n := (Nat.le_self_pow (by decide : 7 ≠ 0) q).trans hs
      have hk : k ≤ n :=
        (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hr)).trans (hf.le.trans h₁)
      have hp : r.totient ≤ q := (Nat.totient_le _).trans
        ((Nat.le_mul_of_pos_left r (by positivity : 0 < 2^k)).trans hf.le)
      exact ⟨k,r,r.totient,hk,hr,Nat.totient_pos.mpr hr,
        Nat.ModEq.pow_totient (Nat.coprime_ordCompl Nat.prime_two hq.ne'),hf,
        (Nat.pow_le_pow_left hp 7).trans hs⟩
    exact ⟨0,q,P,n.zero_le,hq,hP,hm,by simp,hp⟩
  obtain ⟨hgrid,hord⟩ := hN (n+k) (by omega)
  have hlo := hgrid r P hr hP hm (hord P (by omega)) a
  have heq : (r:ℝ) * 2^(n+k) = q * (2:ℝ)^n := by
    rw [← hq',pow_add]
    push_cast
    ring
  rw [heq] at hlo
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hlo
  rw [← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  apply (Nat.floor_le (by positivity)).trans
  rw [Nat.cast_add]
  nlinarith [show (k:ℝ) ≤ n by exact_mod_cast hk]

end RokickiConstant.MixedPower
