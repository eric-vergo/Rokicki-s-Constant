/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedJointTargets
import research.MixedSpacing

/-! # Padding the binary depth to handle the whole exponent quadrant -/

open Filter Real
namespace RokickiConstant.MixedPower

private theorem pad_loss (k : ℕ) :
    (2:ℝ)^k * (2*k*(1 / (2:ℝ)^(4*k))) < 1 / (2:ℝ)^k := by
  have hh : 2*k < (2:ℝ)^(2*k) := by exact_mod_cast Nat.lt_two_pow_self (n := 2*k)
  rw [show 4*k = 2*k+k+k by omega,pow_add,pow_add]
  field_simp
  exact hh

private theorem padded_grid (h : Stammer.proportionalGridLaw) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ n q : ℕ, n ≤ C*k → 0 < q →
      (q^7 ≤ k ∨ ∃ P : ℕ, 0 < P ∧ P^7 ≤ k ∧ 2^P ≡ 1 [MOD q]) →
      ∀ z : ℤ, 2*k*(1 / (2:ℝ)^(4*k)) < |q * (2:ℝ)^n * rokickiConstant - z| := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (shift_grid h (1/(C+1)) (by positivity))
  filter_upwards [eventually_ge_atTop N] with k hk
  intro n q hn hp hs z
  have hh : q^7 ≤ n+k ∨ ∃ P : ℕ, 0 < P ∧ P^7 ≤ n+k ∧ 2^P ≡ 1 [MOD q] := by
    rcases hs with hs | ⟨P,hP,hp',hm⟩
    · exact .inl (hs.trans (Nat.le_add_left _ _))
    exact .inr ⟨P,hP,hp'.trans (Nat.le_add_left _ _),hm⟩
  have hlo := hN (n+k) (by omega) q hp hh (2^k*z)
  have hscale : 1/(C+1:ℝ) * ↑(n+k) ≤ k := by
    rw [one_div,inv_mul_le_iff₀ (by positivity),Nat.cast_add]
    linarith [show (n:ℝ) ≤ C*k by exact_mod_cast hn]
  have hp₁ : (2:ℝ)^(1/(C+1:ℝ) * ↑(n+k)) ≤ (2:ℝ)^k := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) hscale
  have hlow := (one_div_le_one_div_of_le (by positivity) hp₁).trans hlo
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add,
    show (q:ℝ) * (2^n * 2^k) * rokickiConstant - 2^k*z =
      2^k * (q * 2^n * rokickiConstant - z) by ring,
    abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^k)] at hlow
  exact lt_of_mul_lt_mul_left ((pad_loss k).trans_le hlow) (by positivity)

theorem paddedSpacing_of_grid (h : Stammer.proportionalGridLaw) : paddedSpacingLaw := by
  intro C
  filter_upwards [padded_grid h C] with k hk
  intro n m a d e hn hc h₁ h₂
  by_contra hne
  obtain ⟨hp,hs⟩ := offset_period (n := k) (a := a) (d := d) (e := e) hc hne
  obtain ⟨z,hz⟩ := eliminate (n := n) (m := m) (a := a) (d := d) (e := e) hc.2.1 hc.2.2.1 h₁ h₂
  let q := ((2:ℤ)^a * 3^d - 3^e).natAbs
  exact (hk n q hn hp hs z).not_ge hz

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.paddedSpacing_of_grid
