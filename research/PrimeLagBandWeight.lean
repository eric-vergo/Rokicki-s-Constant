/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandEnvelope
import research.PrimeLagBandRestrict

/-! # Summing cap errors and charging one exception in a nonempty band -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {B : Finset ℕ} {m : ℕ} {K : ℝ}

noncomputable def bandWeight (K : ℝ) (y m j : ℕ) :=
  exp (K * (1/2)^j) * ∏ p ∈ primes y j, envelope m p

theorem weight_error (hK : 0 < K) (y m j : ℕ) :
    K/2^(20+j) + ∏ p ∈ primes y j, envelope m p ≤ bandWeight K y m j := by
  have h₁ : 1 ≤ ∏ p ∈ primes y j, envelope m p :=
    one_le_prod fun p hp ↦ envelope_one (all_prime _ (primes_sub _ _ hp)) m
  have h₂ : K/2^(20+j) ≤ K*(1/2)^j := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left hK.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (zero_le_one.trans h₁))
  rw [add_mul,one_mul]
  exact add_le_add_left (h₂.trans (le_mul_of_one_le_right (by positivity) h₁)) _

theorem total_weight (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ,
      ∏ j : Fin (y+1), bandWeight K y m j.val ≤ C * (log y)^(4-m) := by
  obtain ⟨M,hM,hu⟩ := total_envelope
  refine ⟨exp (K*2)*M,by positivity,fun y hy m ↦ ?_⟩
  rw [mul_assoc]
  unfold bandWeight
  rw [prod_mul_distrib,prod_bands,← Real.exp_sum,← mul_sum,Fin.sum_univ_eq_sum_range]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hK.le))
    (hu y hy m) (prod_nonneg fun _ hp ↦ zero_le_one.trans (envelope_one (all_prime _ hp) _))
    (exp_pos _).le

theorem cost_nonneg (hK : 0 ≤ K) (p : ℕ) (e : Label m) : 0 ≤ cost K p e := by
  unfold cost
  split <;> positivity

theorem cost_charge (hK : 0 < K) (e : ↥B → Label m) (he : e ≠ fun _ ↦ none) :
    K * ∏ p, cost K p.val (e p) ≤ ∏ p, cost ((K+1)^2) p.val (e p) := by
  obtain ⟨q,hq⟩ := Function.ne_iff.mp he
  have hq' : (e q).isSome := by cases h : e q <;> simp_all
  rw [← mul_prod_erase _ (fun p : ↥B ↦ cost K p.val (e p)) (mem_univ q),
    ← mul_prod_erase _ (fun p : ↥B ↦ cost ((K+1)^2) p.val (e p)) (mem_univ q),← mul_assoc]
  refine mul_le_mul ?_ (Finset.prod_le_prod (fun p _ ↦ cost_nonneg hK.le _ _) ?_)
    (prod_nonneg fun _ _ ↦ cost_nonneg hK.le _ _) (cost_nonneg (sq_nonneg _) _ _)
  · simp only [cost,hq',if_true,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  intro p _
  unfold cost
  split
  · exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  exact le_rfl

private theorem triangle (a b : ℝ) : |a| ≤ |a-b| + |b| := by
  simpa only [sub_add_cancel] using abs_add_le (a-b) b

theorem uniform_cost (hK : 0 < K) (y j : ℕ) (hm : m ≤ 4)
    (c : (↥(primes y j) → Label m) → ℝ)
    (hu : ∀ e, |c e| ≤ K * ∏ p, cost K p.val (e p))
    (hg : |c (fun _ ↦ none) - ∏ p ∈ primes y j,
        ((p:ℝ)/(p-1))^4 * (1-(m:ℝ)/(p-1))| ≤ K/2^(20+j))
    (e : ↥(primes y j) → Label m) :
    |c e| ≤ bandWeight K y m j * ∏ p, cost ((K+1)^2) p.val (e p) := by
  by_cases he : e = fun _ ↦ none
  · rw [he]
    simp only [cost,Option.isSome_none,Bool.false_eq_true,if_false,prod_const_one,mul_one]
    refine le_trans ?_ (weight_error hK y m j)
    refine (triangle _ _).trans (add_le_add hg ?_)
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) fun p hp ↦
      generic_factor (all_prime _ (primes_sub _ _ hp)) hm
  refine (hu e).trans ((cost_charge hK e he).trans (le_mul_of_one_le_left
    (prod_nonneg fun _ _ ↦ cost_nonneg (sq_nonneg _) _ _) ?_))
  refine le_trans ?_ (weight_error hK y m j)
  exact le_add_of_nonneg_of_le (by positivity)
    (one_le_prod fun _ hp ↦ envelope_one (all_prime _ (primes_sub _ _ hp)) m)

end RokickiConstant.MarkedMoments.Lag.Band
