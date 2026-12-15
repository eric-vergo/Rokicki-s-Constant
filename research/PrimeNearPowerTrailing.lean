/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeNearPowerValuationTargets
import research.PrimeNearPowerWindow

/-! # Trailing zeros force a constant prime word -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower
open Stammer Template

/-- A dyadic approximation within 4/2^L prevents changes up to L−5. -/
private theorem flat {L m i : ℕ} {k : ℤ} (h : |rokickiConstant - k/(2:ℝ)^m| ≤ 4/2^L)
    (hi : m ≤ i) (hi' : i+5 ≤ L) : rokickiDigit i = rokickiDigit (i+1) := by
  have hd (j : ℕ) : fractionalBit rokickiConstant j = (rokickiDigit j : ℤ) := by
    have hp : 0 ≤ rokickiConstant := rokickiConstant_mem_Icc.1
    unfold fractionalBit
    rw [← Int.natCast_floor_eq_floor (by positivity),← nat_floor_two_pow_succ_mul_rokickiConstant_mod_two,
      Int.natCast_mod,Nat.cast_ofNat]
  by_contra he
  have hh : fractionalBit rokickiConstant i ≠ fractionalBit rokickiConstant (i+1) := by
    rw [hd,hd]
    exact_mod_cast he
  apply not_lt_of_ge (change_clear hh ((2:ℤ)^(i-m)*k))
  push_cast
  have hk : (2:ℝ)^(i-m)*k = 2^i*(k/(2:ℝ)^m) := by
    rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hi]
    ring
  rw [hk,← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^i)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have hl : (2:ℝ)^(i+5) ≤ 2^L := pow_le_pow_right₀ (by norm_num) hi'
  rw [pow_add] at hl
  linarith only [hl,show 0 < (2:ℝ)^i by positivity]

theorem dyadic_clearance : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ L : ℕ in atTop,
    ∀ m ≤ L, ∀ k : ℤ, |rokickiConstant - k/(2:ℝ)^m| ≤ 4/2^L →
      (L:ℝ) - m ≤ 5 + C*L*exp (-c*sqrt (log L)) := by
  obtain ⟨C,c,hC,hc,hs⟩ := uniform_index_bound
  refine ⟨2*C,c,by positivity,hc,?_⟩
  filter_upwards [hs] with L hl m hm k hk
  let R := L-m-5
  have hr (j : ℕ) (hj : j < R) : rokickiDigit (m+j) = rokickiDigit m := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,← flat hk (by omega) (by omega : (m+j)+5 ≤ L),ih (by omega)]
  have h₁ : |excess m 1| = 1 := by
    have hb := rokickiDigit_le_one m
    rcases (show rokickiDigit m = 0 ∨ rokickiDigit m = 1 by omega) with h | h <;>
      norm_num [excess,h]
  have he := excess_add 0 m (R*1)
  rw [zero_add,excess_copies (by
    intro j hj i hi
    have hi' : i = 0 := by omega
    simpa [hi'] using hr j hj)] at he
  have hh := (abs_sub _ _).trans (add_le_add (hl (m+R*1) (by omega)) (hl m hm))
  rw [he,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg R),h₁,mul_one,
    Erdos696.swError] at hh
  have hL : (L:ℝ) ≤ R+m+5 := by exact_mod_cast (show L ≤ R+m+5 by omega)
  linarith only [hL,hh]

theorem trailingLaw_proof : trailingLaw := by
  obtain ⟨C,c,hC,hc,hs⟩ := dyadic_clearance
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [hs] with L hl J D hn a ha m hm hd
  obtain ⟨b,rfl⟩ := hd
  have he := round_close hn (x := 0) (k := 0) (by norm_num) ha (by simp)
  rw [sub_zero,sub_zero,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at he
  have h : (2:ℝ)^(J-m)*b/2^J = b/(2:ℝ)^m := by
    rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (hm.trans hn.2.1)]
    field_simp
  rw [h] at he
  exact hl m hm b he

end RokickiConstant.MarkedMoments.Lag.NearPower

#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.dyadic_clearance
#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.trailingLaw_proof
