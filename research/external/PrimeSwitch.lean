/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchPrefix
import research.PrimeSwitchScale
import research.PrimeTemplateBudget
import research.external.PrimeLagNearLinear
import research.external.StammerDiscrepancy

/-! # Uniform directed unequal pairs among the actual odd primes -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch
open Template

private theorem lead_eq (k : ℕ) : lead k = -Stammer.excess 0 k := by
  have hs (i : ℕ) : raceSign i = 1 - 2*(rokickiDigit i : ℝ) := by
    unfold raceSign rokickiDigit oddPrime
    split <;> norm_num
  simp only [lead,Stammer.excess,zero_add,hs,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,mul_one,← mul_sum]
  ring

private theorem uniform_lead :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i ≤ 3*n,
      |lead i| ≤ K*n*exp (-c * sqrt (log n)) := by
  obtain ⟨C,c,hC,hc,ht⟩ := Stammer.uniform_index_bound
  have hu : Tendsto (fun n : ℕ ↦ 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  refine ⟨3*C,c,by positivity,hc,?_⟩
  filter_upwards [hu.eventually ht,eventually_gt_atTop 0] with n hn hn₀ i hi
  rw [lead_eq,abs_neg]
  refine (hn i hi).trans ?_
  rw [Erdos696.swError,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,
    show C * (3*(n:ℝ)) = 3*C*n by ring]
  refine mul_le_mul_of_nonneg_left (exp_monotone ?_) (by positivity)
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  exact sqrt_le_sqrt (log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem shellLaw_proof : shellLaw := by
  obtain ⟨K,c,hK,hc,he⟩ := uniform_lead
  exact shell_of_discrepancy (budgetLaw_of_even lagProgressions_proof Band.evenInput_proof)
    hK hc he

theorem prefixLaw_proof : prefixLaw := prefix_of_shell shellLaw_proof

#print directed
#print shellLaw
#print prefixLaw
#print transferLaw

end RokickiConstant.MarkedMoments.Lag.Switch
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.shellLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.prefixLaw_proof
