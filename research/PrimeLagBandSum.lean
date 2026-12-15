/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandGlobal
import research.PrimeLagBandCost

/-! # Weighted sums of the joint test -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {m p y : ℕ} {S : Finset ℕ} {K : ℝ}

theorem hit_visible {a : Fin m → ℕ} {l : Label m} (hl : l.isSome)
    (hh : hit p a l ≠ 0) : visibleAt a p := by
  rcases l with _|⟨b,s⟩
  · contradiction
  cases b
  · rw [hit] at hh
    split at hh
    next h =>
      obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h.1
      exact Or.inr ⟨i,j,hij,h.2 i hi j hj⟩
    contradiction
  rw [hit] at hh
  split at hh
  next h =>
    obtain ⟨i,hi⟩ := h.1
    exact Or.inl ⟨i,h.2 i hi⟩
  contradiction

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

theorem jointSumLaw_proof : jointSumLaw := by
  obtain ⟨C,K,hC,hK,hg⟩ := jointExpansionLaw_proof
  obtain ⟨k,hk⟩ := exists_nat_gt (32*K)
  refine ⟨C,hC,k,fun y hy m σ hσ ι T w a S hS hv U hU hu ↦ ?_⟩
  have hm : m ≤ 4 := by simpa using Fintype.card_le_of_surjective σ hσ
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  obtain ⟨c,hf,hc⟩ := hg y hy m σ hσ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (all_charges hK hk.le hm hS)
    (by positivity : 0 ≤ C * (log y)^(4-m) * U))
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

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.jointSumLaw_proof
