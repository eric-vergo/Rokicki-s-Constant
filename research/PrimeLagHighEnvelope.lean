/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighGlobalTargets
import research.PrimeLagBandMass

/-! # Uniform generic factor outside finitely many small primes -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High
variable {l : ℕ}
variable {m p y : ℕ}

noncomputable def penalty (l : ℕ) := (2:ℝ)^l * (1+l)

theorem one_penalty (l : ℕ) : 1 ≤ penalty l :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (le_add_of_nonneg_right (by positivity))

noncomputable def envelope (l m p : ℕ) :=
  ((p:ℝ)/(p-1))^(l-m) * if p ≤ l then penalty l else 1

theorem envelope_one (hp : p.Prime) (m : ℕ) : 1 ≤ envelope l m p := by
  have hd : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ ((one_le_div hd).mpr (sub_le_self _ zero_le_one))) (by split; exact one_penalty _; exact le_rfl)

private theorem large_factor {x : ℝ} (hx : (l:ℝ)+1 ≤ x) (hx' : 2 ≤ x) (hm : m ≤ l) :
    |(x/(x-1))^l * (1-(m:ℝ)/(x-1))| ≤ (x/(x-1))^(l-m) := by
  have h₀ : 0 < x := by linarith
  have hd : 0 < x-1 := by linarith
  have hm' : (m:ℝ) ≤ l := by exact_mod_cast hm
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
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (x/(x-1))^l)).trans_eq ?_
  conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel hm]
  rw [pow_add,mul_assoc,← mul_pow,show x/(x-1)*((x-1)/x) = 1 by field_simp,
    one_pow,mul_one]

theorem generic_factor (hp : p.Prime) (hm : m ≤ l) :
    |((p:ℝ)/(p-1))^l * (1-(m:ℝ)/(p-1))| ≤ envelope l m p := by
  unfold envelope
  split
  · have hx : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have hd : 0 < (p:ℝ)-1 := by linarith
    have hm' : (m:ℝ) ≤ l := by exact_mod_cast hm
    have h₁ : (p:ℝ)/(p-1) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
    have h₂ : (m:ℝ)/(p-1) ≤ l := div_le_of_le_mul₀ hd.le (by positivity)
      (hm'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)))
    have h₃ : 0 ≤ (m:ℝ)/(p-1) := by positivity
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((p:ℝ)/(p-1))^l)]
    refine le_trans (b := (2:ℝ)^l * (1+l)) (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) (by positivity)) ?_
    exact le_mul_of_one_le_left (zero_le_one.trans (one_penalty _))
      (one_le_pow₀ ((one_le_div hd).mpr (sub_le_self _ zero_le_one)))
  next h =>
    rw [mul_one]
    exact large_factor (by exact_mod_cast (show l+1 ≤ p by omega))
      (by exact_mod_cast hp.two_le) hm

theorem total_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ,
      ∏ p ∈ allPrimes y, envelope l m p ≤ C * (log y)^(l-m) := by
  obtain ⟨M,hM,hu⟩ := primeTestMassLaw_proof
  have hp := zero_lt_one.trans_le (one_penalty l)
  refine ⟨(penalty l)^(l+1) * (1+M)^l,by positivity,fun y hy m ↦ ?_⟩
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hf : #((allPrimes y).filter (· ≤ l)) ≤ l+1 := by
    rw [← card_range (l+1)]
    exact card_le_card fun p hp ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  unfold envelope
  rw [prod_mul_distrib,← prod_filter,prod_const,prod_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (prod_nonneg fun p hp ↦
      div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (all_prime p hp).one_le)))
      (hu y hy).2 (l-m)) (pow_le_pow_right₀ (one_penalty l) hf) (by positivity) (by positivity)).trans ?_
  rw [mul_pow,mul_comm _ ((penalty l)^(l+1)),← mul_assoc]
  gcongr
  exact (pow_le_pow_left₀ hM.le (le_add_of_nonneg_left zero_le_one : M ≤ 1+M) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right hM.le) (Nat.sub_le ..))

end RokickiConstant.MarkedMoments.Lag.Band.High
