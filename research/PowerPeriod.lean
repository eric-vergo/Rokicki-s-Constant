/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CenteredPeriod
import research.PowerOrderTargets
import RokickiConstant.General.Diophantine

/-! # Applying a centered excursion to the signed repetend -/

open Filter Finset Real
namespace RokickiConstant.Stammer
open MarkedMoments

theorem powerContainment_of_deficit
    (h : Tendsto (fun x : ℕ ↦ 2 * (x.primeCounting : ℝ) - (2*x).primeCounting) atTop atTop) :
    powerContainment := by
  filter_upwards [oddPrime_strictMono.tendsto_atTop.eventually (h.eventually_ge_atTop 4)]
    with n hn
  rw [primeCounting_oddPrime] at hn
  by_contra! hlt
  have hp := Nat.monotone_primeCounting hlt.le
  rw [primeCounting_oddPrime] at hp
  have ht : ((2*n+2 : ℕ) : ℝ) ≤ (2*oddPrime n).primeCounting := by exact_mod_cast hp
  push_cast at hn ht
  linarith

theorem prime_sign_digit (i : ℕ) :
    (ZMod.χ₄ (oddPrime i) : ℝ) = 1 - 2 * (rokickiDigit i : ℝ) := by
  rcases oddPrime_mod_four i with hv | hv
  · rw [ZMod.χ₄_nat_one_mod_four hv, rokickiDigit_eq_zero_iff.mpr hv]
    norm_num
  · rw [ZMod.χ₄_nat_three_mod_four hv, rokickiDigit_eq_one_iff.mpr hv]
    norm_num

theorem period_digit_reduce {P n k : ℕ} (hp : 0 < P)
    (hper : ∀ i : ℕ, i + P < k → rokickiDigit (n+i+P) = rokickiDigit (n+i))
    (i : ℕ) (hi : i < k) : rokickiDigit (n+i) = rokickiDigit (n+i%P) := by
  induction i using Nat.strong_induction_on
  rename_i i ih
  by_cases he : i < P
  · rw [Nat.mod_eq_of_lt he]
  rw [Nat.mod_eq_sub_mod (by omega : P ≤ i), ← ih (i-P) (by omega) (by omega),
    ← hper (i-P) (by omega), Nat.add_assoc, Nat.sub_add_cancel (by omega)]

theorem digit_period_centered {n k Z P : ℕ} (hp : 0 < P)
    (hz : Z ≤ oddPrime (n+k))
    (hper : ∀ i : ℕ, i + P < k → rokickiDigit (n+i+P) = rokickiDigit (n+i)) :
    ∃ m : ℝ, |m| ≤ 1 ∧ ∀ H x : ℕ, |primeSegment (oddPrime n) Z H x m| ≤ 4 * P := by
  let s := fun i : ℕ ↦ (ZMod.χ₄ (oddPrime (n+i%P)) : ℝ)
  have hs (i : ℕ) : |s i| ≤ 1 := by
    unfold s
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num
  have hr (i : ℕ) : s (i+P) = s i := by simp [s]
  have hmatch (i : ℕ) (hi : i < k) :
      (ZMod.χ₄ (oddPrime (n+i)) : ℝ) = s i := by
    unfold s
    rw [prime_sign_digit, prime_sign_digit, period_digit_reduce hp hper i hi]
  exact ⟨_, centeredPeriod_at hp hz hs hr hmatch⟩

theorem powerDigit_of_excursion (hc : powerContainment) (he : powerExcursionLaw) :
    powerDigitLaw := by
  filter_upwards [hc, oddPrime_strictMono.tendsto_atTop.eventually he]
    with n hn hx P hp hper
  rw [two_mul n] at hn
  obtain ⟨m,hm,hw⟩ := digit_period_centered hp hn hper
  obtain ⟨x,_,hs⟩ := hx _ hm
  have hb := pow_le_pow_left₀ (abs_nonneg _) (hw (powerWidth (oddPrime n)) x) 2
  rw [sq_abs] at hb
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← rpow_natCast ((oddPrime n : ℝ) ^ (1/6 : ℝ)) 2, ← rpow_mul (Nat.cast_nonneg _),
    show (1/6 : ℝ) * (2 : ℕ) = 1/3 by norm_num]
  refine hs.trans ?_
  have ht := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2048 * log (oddPrime n)^16 by positivity)
  refine ht.trans ?_
  linarith only [show 0 ≤ log (oddPrime n)^16 * (P : ℝ)^2 by positivity]

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.powerDigit_of_excursion
