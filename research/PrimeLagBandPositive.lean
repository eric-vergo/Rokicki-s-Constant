/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandEuler
import research.PrimeLagBandHarmonic

/-! # The prime-value mass omitted by truncating a band -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {B : Finset ℕ}

theorem euler_pos (hb : ∀ p ∈ B, Nat.Prime p) : 0 < euler B :=
  prod_pos fun p hp ↦ add_pos_of_pos_of_nonneg one_pos (g_bound (hb p hp)).1

private theorem band_euler_le (y j : ℕ) : euler (primes y j) ≤ 2^18 := by
  have hp (p) (h : p ∈ primes y j) := all_prime _ (primes_sub _ _ h)
  have hs : ∑ p ∈ primes y j, g p ≤ 8 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (bandHarmonicLaw_proof y j)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num))
    rw [mul_sum]
    exact sum_le_sum fun p h ↦ (g_bound (hp p h)).2.2.trans_eq (by ring)
  calc
    _ ≤ ∏ p ∈ primes y j, exp (g p) := Finset.prod_le_prod
      (fun p h ↦ add_nonneg zero_le_one (g_bound (hp p h)).1)
      (fun _ _ ↦ by rw [add_comm]; exact add_one_le_exp _)
    _ ≤ exp 8 := by rw [← Real.exp_sum]; exact exp_le_exp.mpr hs
    _ = (exp 1)^8 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 3^8 := pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

theorem omitted_mass (hb : ∀ p ∈ B, Nat.Prime p) (L : ℕ) :
    2^L * (euler B - truncated B L 1) ≤ euler B ^ 2 := by
  let W (s : Finset ℕ) := ∏ p ∈ s, g p
  have hW (s : Finset ℕ) (hs : s ∈ B.powerset) : 0 ≤ W s :=
    prod_nonneg fun p h ↦ (g_bound (hb _ (mem_powerset.mp hs h))).1
  have h₁ : euler B = ∑ s ∈ B.powerset, W s := by
    unfold euler W
    simp_rw [add_comm (1:ℝ)]
    rw [prod_add_one]
  have h₂ : truncated B L 1 = ∑ s ∈ B.powerset.filter (fun s ↦ s.card ≤ L), W s :=
    sum_congr rfl fun s hs ↦ prod_congr rfl fun p hp ↦
      first_local (hb _ (mem_powerset.mp (mem_filter.mp hs).1 hp))
  rw [h₂,h₁,← sum_filter_add_sum_filter_not B.powerset (fun s ↦ s.card ≤ L) W,add_sub_cancel_left]
  rw [sum_filter_add_sum_filter_not,← h₁,mul_sum]
  refine le_trans (b := ∑ s ∈ B.powerset, ∏ p ∈ s, 2 * g p) ?_ ?_
  · refine le_trans (b := ∑ s ∈ B.powerset.filter (fun s ↦ ¬ s.card ≤ L),
      ∏ p ∈ s, 2 * g p) ?_ ?_
    · refine sum_le_sum fun s hs ↦ ?_
      rw [prod_mul_distrib,prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (not_le.mp (mem_filter.mp hs).2).le) (hW s (mem_filter.mp hs).1)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun s hs _ ↦
      prod_nonneg fun p h ↦ mul_nonneg (by norm_num) (g_bound (hb _ (mem_powerset.mp hs h))).1
  rw [← prod_add_one,euler,← prod_pow]
  exact Finset.prod_le_prod (fun p h ↦ add_nonneg
    (mul_nonneg (by norm_num) (g_bound (hb p h)).1) zero_le_one) fun p _ ↦ by
      nlinarith only [sq_nonneg (g p)]

theorem positive_part (y j : ℕ) :
    (1 - 1/(4 * 2^j)) * euler (primes y j) ≤ truncated (primes y j) (20+j) 1 := by
  have hb (p) (hp : p ∈ primes y j) := all_prime _ (primes_sub _ _ hp)
  have he := (euler_pos hb).le
  have ht := omitted_mass hb (20+j)
  have hu := mul_le_mul_of_nonneg_right (band_euler_le y j) he
  rw [pow_add,sq] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 * 2^j by positivity)
  rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity : (4:ℝ) * 2^j ≠ 0)]
  linarith only [ht,hu]

end RokickiConstant.MarkedMoments.Lag.Band
