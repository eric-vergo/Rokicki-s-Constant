/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandGlobalTargets
import research.PrimeLagBandMass

/-! # Generic factor of the joint four-slot sum -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {m p y : ℕ}

noncomputable def envelope (m p : ℕ) :=
  ((p:ℝ)/(p-1))^(4-m) * if p ≤ 3 then 64 else 1

theorem envelope_one (hp : p.Prime) (m : ℕ) : 1 ≤ envelope m p := by
  have hd : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ ((one_le_div hd).mpr (sub_le_self _ zero_le_one))) (by split <;> norm_num)

private theorem large_factor {x : ℝ} (hx : 5 ≤ x) (hm : m ≤ 4) :
    |(x/(x-1))^4 * (1-(m:ℝ)/(x-1))| ≤ (x/(x-1))^(4-m) := by
  have h₀ : 0 < x := by linarith
  have hd : 0 < x-1 := by linarith
  have hm' : (m:ℝ) ≤ 4 := by exact_mod_cast hm
  have h₁ : (m:ℝ)/(x-1) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have h₂ : 1 - (m:ℝ)/(x-1) ≤ ((x-1)/x)^m := by
    have h : -2 ≤ -(1/x) := by
      have h' : 1/x ≤ 1 := (div_le_one h₀).mpr (by linarith)
      linarith
    refine (sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg m) hd
      (sub_le_self _ zero_le_one)) (1:ℝ)).trans ?_
    rw [show (x-1)/x = 1 + -(1/x) by field_simp; ring]
    exact le_trans (le_of_eq (by ring)) (one_add_mul_le_pow h m)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₁))]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (x/(x-1))^4)).trans_eq ?_
  conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel hm]
  rw [pow_add,mul_assoc,← mul_pow,show x/(x-1)*((x-1)/x) = 1 by field_simp,
    one_pow,mul_one]

theorem generic_factor (hp : p.Prime) (hm : m ≤ 4) :
    |((p:ℝ)/(p-1))^4 * (1-(m:ℝ)/(p-1))| ≤ envelope m p := by
  unfold envelope
  split
  · have hx : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have hd : 0 < (p:ℝ)-1 := by linarith
    have hm' : (m:ℝ) ≤ 4 := by exact_mod_cast hm
    have h₁ : (p:ℝ)/(p-1) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
    have h₂ : (m:ℝ)/(p-1) ≤ 4 := (div_le_iff₀ hd).mpr (by linarith)
    have h₃ : 0 ≤ (m:ℝ)/(p-1) := by positivity
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((p:ℝ)/(p-1))^4)]
    refine le_trans (b := (2:ℝ)^4 * 4) (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) (by norm_num)) ?_
    rw [show (2:ℝ)^4 * 4 = 64 by norm_num]
    exact le_mul_of_one_le_left (by norm_num : (0:ℝ) ≤ 64)
      (one_le_pow₀ ((one_le_div hd).mpr (sub_le_self _ zero_le_one)))
  next h =>
    rw [mul_one]
    exact large_factor (by exact_mod_cast (show 5 ≤ p by
      have hn : p ≠ 4 := by rintro rfl; revert hp; decide
      omega)) hm

theorem total_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ,
      ∏ p ∈ allPrimes y, envelope m p ≤ C * (log y)^(4-m) := by
  obtain ⟨M,hM,hu⟩ := primeTestMassLaw_proof
  refine ⟨64^4 * (1+M)^4,by positivity,fun y hy m ↦ ?_⟩
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hf : #((allPrimes y).filter (· ≤ 3)) ≤ 4 := by
    rw [← card_range 4]
    exact card_le_card fun p hp ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  unfold envelope
  rw [prod_mul_distrib,← prod_filter,prod_const,prod_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (prod_nonneg fun p hp ↦
      div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (all_prime p hp).one_le)))
      (hu y hy).2 (4-m)) (pow_le_pow_right₀ (by norm_num) hf) (by positivity) (by positivity)).trans ?_
  rw [mul_pow,mul_comm _ ((64:ℝ)^4),← mul_assoc]
  gcongr
  exact (pow_le_pow_left₀ hM.le (le_add_of_nonneg_left zero_le_one : M ≤ 1+M) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right hM.le) (Nat.sub_le ..))

end RokickiConstant.MarkedMoments.Lag.Band
