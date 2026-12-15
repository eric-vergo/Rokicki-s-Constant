/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordScale
import research.PrimeTemplateBudget
import research.external.PrimeLagNearLinear
import research.external.StammerDiscrepancy

/-! # Frequent binary words in every late odd-prime shell -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Template

private theorem lead_eq (k : ℕ) : Switch.lead k = -Stammer.excess 0 k := by
  have hs (i : ℕ) : raceSign i = 1 - 2*(rokickiDigit i : ℝ) := by
    unfold raceSign rokickiDigit oddPrime
    split <;> norm_num
  simp only [Switch.lead,Stammer.excess,zero_add,hs,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,mul_one,← mul_sum]
  ring

theorem uniform_lead :
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i ≤ 3*n,
      |Switch.lead i| ≤ K*n*exp (-c * sqrt (log n)) := by
  obtain ⟨C,c,hC,hc,ht⟩ := Stammer.uniform_index_bound
  have hu : Tendsto (fun n : ℕ ↦ 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  refine ⟨3*C+1,c,by linarith,hc,?_⟩
  filter_upwards [hu.eventually ht,eventually_gt_atTop 0] with n hn hn₀ i hi
  rw [lead_eq,abs_neg]
  refine (hn i hi).trans ?_
  rw [Erdos696.swError,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,
    show C * (3*(n:ℝ)) = 3*C*n by ring]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    (exp_monotone ?_) (by positivity) (by positivity)
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  exact sqrt_le_sqrt (log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private theorem shell_counts : escapeLaw ∧ nearLimitLaw := by
  obtain ⟨K,c,hK,hc,he⟩ := uniform_lead
  exact counts_of_discrepancy (budgetLaw_of_even lagProgressions_proof Band.evenInput_proof)
    hK hc he

theorem escapeLaw_proof : escapeLaw := shell_counts.1

theorem supportLaw_proof : supportLaw := by
  obtain ⟨c,_,h⟩ := escapeLaw_proof
  intro A hA
  filter_upwards [h A hA] with n hn k hk hL
  by_contra! hsmall
  have hm := hn k hk hL _ (Nat.le_of_lt_succ hsmall)
  have hz : misses n k ((starts n k).image (primeBlock k)) = 0 := by
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun i hi hne ↦ hne (mem_image_of_mem _ hi)
  rw [hz,Nat.cast_zero] at hm
  exact (exp_pos _).not_ge hm

theorem nearLimitLaw_proof : nearLimitLaw := shell_counts.2

theorem abundanceLaw_proof : abundanceLaw := abundance_of_limit nearLimitLaw_proof

#print RokickiConstant.primeBlock
#print starts
#print copies
#print misses
#print supportLaw
#print escapeLaw
#print nearLimitLaw
#print abundanceLaw

end RokickiConstant.MarkedMoments.Lag.Words

#print axioms RokickiConstant.MarkedMoments.Lag.Words.periodic_suffix
#print axioms RokickiConstant.MarkedMoments.Lag.Words.balanced
#print axioms RokickiConstant.MarkedMoments.Lag.Words.card_marked
#print axioms RokickiConstant.MarkedMoments.Lag.Words.word_budget
#print axioms RokickiConstant.MarkedMoments.Lag.Words.rare_bounds
#print axioms RokickiConstant.MarkedMoments.Lag.Words.dichotomy
#print axioms RokickiConstant.MarkedMoments.Lag.Words.count
#print axioms RokickiConstant.MarkedMoments.Lag.Words.counts_of_discrepancy
#print axioms RokickiConstant.MarkedMoments.Lag.Words.abundance_of_limit
#print axioms RokickiConstant.MarkedMoments.Lag.Words.uniform_lead
#print axioms RokickiConstant.MarkedMoments.Lag.Words.escapeLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.nearLimitLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.abundanceLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.supportLaw_proof
