/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapStageTargets
import research.PrimeGapDensity

/-! # Fixed differences are sparse among prime indices -/

open Filter Finset Topology
namespace RokickiConstant.GapModel
open PNT PrimeGapDensity

theorem primes_mono : StrictMono primes := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem all_prime_density : HasPrimeDensity (fun _ ↦ True) 1 := by
  have h := hasPrimeDensity_mod (q := 1) (a := 0) one_pos (by decide) one_pos
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h
  exact h.congr_finite ∅ fun _ _ _ ↦ by simp [Nat.mod_one]

theorem pair_index_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (primeCount (fun p ↦ (p+d).Prime) (primes n) : ℝ) / n) atTop
      (𝓝 0) := by
  have hh := ((pairDensityZero_proof d hd).tendsto_div all_prime_density one_ne_zero).comp
    primes_mono.tendsto_atTop
  have ha (n : ℕ) : primeCount (fun _ ↦ True) (primes n) = n := by
    simp only [primeCount, and_true, ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  simpa [Function.comp_def, ha] using hh

theorem shortCount_bound (B n : ℕ) :
    shortCount B n ≤ ∑ d ∈ Icc 1 B, primeCount (fun p ↦ (p+d).Prime) (primes n) := by
  classical
  refine le_trans ?_ (primeCount_exists_le (Icc 1 B) (fun d p ↦ (p+d).Prime) _)
  unfold shortCount primeCount
  refine card_le_card_of_injOn primes ?_ (Set.injOn_of_injective primes_mono.injective)
  intro i hi
  obtain ⟨hi, hs⟩ := mem_filter.mp hi
  have hlt : primes i < primes (i+1) := primes_mono (Nat.lt_succ_self i)
  simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
  refine ⟨primes_mono (mem_range.mp hi), Nat.prime_nth_prime _,
    step primes i, mem_Icc.mpr ⟨by unfold step; omega, hs⟩, ?_⟩
  rw [step, Nat.add_sub_of_le hlt.le]
  exact Nat.prime_nth_prime _

theorem stageInputLaw_proof : stageInputLaw := by
  intro B A
  have ht := tendsto_finsetSum (Icc 1 B) fun d hd ↦ pair_index_limit (mem_Icc.mp hd).1
  simp only [sum_const_zero, ← sum_div] at ht
  have hu := ht.const_mul (A : ℝ)
  rw [mul_zero] at hu
  filter_upwards [hu (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with n hn hp
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hn
  exact (Nat.mul_le_mul_left A (shortCount_bound B n)).trans (by exact_mod_cast hn.le)

end RokickiConstant.GapModel
