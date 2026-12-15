/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighCost
import research.PrimeLagHighGlobal
import research.PrimeLagBandSum

/-! # Arbitrary order sums over a prescribed set of primes -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High
variable {l : ℕ}
variable {m y : ℕ} {S : Finset ℕ}

private theorem charge_eq {ι : Type} {T : Finset ι} {w : ι → ℝ} {a : ι → Fin m → ℕ}
    {e : ↥(allPrimes y) → Label m}
    (hv : ∀ i ∈ T, w i ≠ 0 → ∀ p ∈ allPrimes y, visibleAt (a i) p → p ∈ S)
    (hn : ∑ i ∈ T, w i * event (allPrimes y) (extendLabel e) (a i) ≠ 0) (K : ℝ)
    (p : ↥(allPrimes y)) :
    cost K p.val (e p) = charged K S p.val (e p) := by
  unfold cost charged
  split
  next h =>
    obtain ⟨i,hi,h₁⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hw,he⟩ := mul_ne_zero_iff.mp h₁
    have he' := (prod_ne_zero_iff.mp he) p.val p.property
    simp only [extendLabel,dif_pos p.property] at he'
    rw [if_pos (hv i hi hw p.val p.property (hit_visible h he'))]
  rfl

theorem jointSumLaw_proof : jointSumLaw l := by
  obtain ⟨C,K,hC,hK,hg⟩ := jointExpansionLaw_proof (l := l)
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*2^l:ℝ)*K)
  refine ⟨C,hC,k,fun y hy m σ hσ ι T w a S hS hv U hU hu ↦ ?_⟩
  have hm : m ≤ l := by simpa using Fintype.card_le_of_surjective σ hσ
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  obtain ⟨c,hf,hc⟩ := hg y hy m σ hσ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (all_charges hK hk.le hm hS)
    (by positivity : 0 ≤ C * (log y)^(l-m) * U))
  simp_rw [hf,mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ ↦ ?_)
  simp_rw [fun i ↦ mul_left_comm (w i) (c e),← mul_sum]
  rw [abs_mul]
  by_cases h : ∑ i ∈ T, w i * event (allPrimes y) (extendLabel e) (a i) = 0
  · rw [h,abs_zero,mul_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ charged_nonneg hK _ _ _)
  refine (mul_le_mul (hc e) (hu (extendLabel e)) (abs_nonneg _)
    ((abs_nonneg _).trans (hc e))).trans_eq ?_
  simp_rw [charge_eq hv h K]
  ring

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.jointSumLaw_proof
