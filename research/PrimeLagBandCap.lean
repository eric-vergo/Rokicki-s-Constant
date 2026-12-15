/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandRateTargets
import research.PrimeLagBandCompare
import research.PrimeLagRepeated

/-! # An elementary cap on a prime discrepancy with one divisor factor -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem totient_cost {m : ℕ} (hm : Squarefree m) :
    (m:ℝ) / m.totient ≤ divisorsCount m := by
  have hp (p) (h : p ∈ m.primeFactors) := Nat.prime_of_mem_primeFactors h
  have he : period m.primeFactors = m := Nat.prod_primeFactors_of_squarefree hm
  have hv := (euler_ratio hp).symm.trans (euler_divisors hp)
  rw [he] at hv
  rw [hv]
  refine le_trans (b := ∑ _ ∈ m.divisors, (1:ℝ)) (sum_le_sum fun d hd ↦ ?_) ?_
  · rw [diagonalMass_squarefree (hm.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
    exact div_le_self zero_le_one (by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd))
  simp [divisorsCount]

noncomputable def plainCap (n m : ℕ) := 8 * (n:ℝ) * log n * divisorsCount m / m

theorem plain_cap {n m : ℕ} (hn : 0 < n) (hl : 1 ≤ log n)
    (hz : (oddPrime (2*n):ℝ) ≤ 6*n*log n) (hm : m ∈ squarefreeRange (cutoff n)) :
    primeDiscrepancy (oddPrime n) (oddPrime (2*n)) m (plainCap n m) := by
  intro a _
  obtain ⟨hm,hu,hs⟩ := sf_mem hm
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hu.trans (cutoff_small hn)
  have ht : 1 ≤ (divisorsCount m:ℝ) := by
    exact_mod_cast (show 1 ≤ divisorsCount m from
      card_pos.mpr ⟨m,Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩⟩)
  have hL : (n:ℝ) ≤ n*log n := le_mul_of_one_le_right (Nat.cast_nonneg _) hl
  have hP : (n:ℝ)*log n ≤ n*log n*divisorsCount m :=
    le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hL) ht
  rw [interval_count,abs_le]
  unfold plainCap
  constructor
  · have h : (n:ℝ) / m.totient ≤ 8*n*log n*divisorsCount m/m := by
      rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_div_assoc]
      linarith only [mul_le_mul_of_nonneg_left (totient_cost hs) (Nat.cast_nonneg (α:=ℝ) n),
        mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) (divisorsCount m)),
        ((Nat.cast_nonneg _).trans hL).trans hP]
    linarith only [h,Nat.cast_nonneg (α:=ℝ)
      #{p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)) | p ≡ a [MOD m]}]
  refine (sub_le_self _ (by positivity)).trans ((class_upper _ _ m a hm).trans ?_)
  rw [le_div_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  linarith only [hz,hm',hL,hP,Nat.cast_nonneg (α:=ℝ) n]

def expCost (k : ℕ) := 2^(2*k+1)

theorem cap_sum (k : ℕ) {n : ℕ} (hn : 0 < n) (hl : 1 ≤ log n)
    {E : ℕ → ℝ} (he : ∀ m, E m ≤ plainCap n m) :
    ∑ m ∈ squarefreeRange (cutoff n), (divisorsCount m:ℝ)^(2*k) * E m ≤
      8 * 2^(expCost k) * (log n)^(expCost k+1) * n := by
  have hp := zero_lt_one.trans_le hl
  refine le_trans (b := 8*n*log n * ∑ m ∈ Ioc 0 n, (divisorsCount m:ℝ)^(2*k+1) / m) ?_ ?_
  · rw [mul_sum]
    refine le_trans (b := ∑ m ∈ squarefreeRange (cutoff n),
      8*n*log n * ((divisorsCount m:ℝ)^(2*k+1) / m)) ?_ ?_
    · refine sum_le_sum fun m _ ↦ (mul_le_mul_of_nonneg_left (he m)
        (by positivity : 0 ≤ (divisorsCount m:ℝ)^(2*k))).trans_eq ?_
      unfold plainCap
      rw [pow_succ]
      ring
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro m hm
    obtain ⟨hm,hu,_⟩ := sf_mem hm
    exact mem_Ioc.mpr ⟨hm,hu.trans (cutoff_small hn)⟩
  refine (mul_le_mul_of_nonneg_left (divisorPowerLaw_proof (2*k+1) n)
    (by positivity : 0 ≤ 8*n*log n)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show 1 + log n ≤ 2*log n by linarith) (expCost k))
    (by positivity : 0 ≤ 8*n*log n)).trans_eq ?_
  rw [mul_pow,pow_succ]
  ring

end RokickiConstant.MarkedMoments.Lag.Band
