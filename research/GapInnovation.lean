/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapInnovationStep
import research.GapRawStride
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # An empirical distribution input for Erdős 251 -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem total_prefix_mass (I : Finset ℕ) (L h : ℕ) :
    ∑ i ∈ I, prefixMass I L (h+1) i = rawSquares L 2 h I := by
  let Y := signatureWord L 2 h
  unfold rawSquares
  rw [← sum_fiberwise_of_maps_to (s := I) (g := Y) (t := I.image Y)
    (fun _ hi ↦ mem_image_of_mem _ hi)]
  refine sum_congr rfl fun w _ ↦ ?_
  have he (i) (hi : i ∈ I.filter fun i ↦ Y i = w) :
      prefixMass I L (h+1) i = ((I.filter fun u ↦ Y u = w).card:ℝ) := by
    change ((I.filter fun u ↦ Y u = Y i).card:ℝ) = _
    rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,sq]

theorem raw_innovation_bound {L h : ℕ} {I : Finset ℕ} {x : ℝ}
    (hx : 200 ≤ x) (hL : 2 ≤ L) (ha : (1-2/x)^(2^(L-2):ℕ) ≤ 1/16)
    (hi : ∀ i ∈ I, L+2 ≤ i) (hb : innovationBudget I L h x) :
    rawSquares L 2 h I ≤ ((29/40)/x)^(h+1) * (I.card:ℝ)^2 := by
  have hx' : 0 < x := by linarith
  have hu (k : ℕ) (hk : k ≤ h+1) :
      ∑ i ∈ I, prefixMass I L k i ≤ ((29/40)/x)^k * (I.card:ℝ)^2 := by
    induction k with
    | zero =>
      have he (i) (_ : i ∈ I) : prefixMass I L 0 i = I.card := by
        simp [prefixMass,show ∀ u, prefixAt L 0 u = prefixAt L 0 i from
          fun u ↦ funext fun j ↦ Fin.elim0 j]
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul,pow_zero,one_mul,sq]
    | succ k ih =>
      refine (innovation_step hx hL ha hi hb (by omega : k ≤ h)).trans ?_
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
  rw [← total_prefix_mass]
  exact hu _ le_rfl

theorem raw_of_innovation (hb : innovationInput) : rawStrideInput := by
  intro ε he c hc hc'
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (hb ε he).mono fun h hh ↦ (hh.and_eventually
    (hl.eventually_ge_atTop 200)).mono ?_
  rintro N ⟨⟨L,hL,hN,ha,I,hi,hw,hu⟩,hx⟩
  change 200 ≤ log N at hx
  have hx' : 0 < log N := by linarith
  refine ⟨L,hN,I,hi,hw,?_⟩
  have hm := raw_innovation_bound hx hL ha (I := I)
    (fun i h ↦ by have := (mem_Ico.mp (hi h)).1; omega) hu
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (c*log N)^(h+1))).trans ?_
  rw [← mul_assoc,← mul_pow]
  have h₀ : c*log N*(29/40/log N) ≤ 1 := by
    rw [show c*log N*(29/40/log N)=c*(29/40) by field_simp]
    linarith only [hc',exp_one_lt_d9]
  have ht : I.card ≤ N := (card_le_card hi).trans (by rw [Nat.card_Ico]; omega)
  exact (mul_le_mul (pow_le_one₀ (by positivity) h₀) (pow_le_pow_left₀
    (by positivity) (Nat.cast_le.mpr ht) _) (by positivity) zero_le_one).trans_eq (one_mul _)

theorem innovationCriterion_proof : innovationCriterion :=
  fun h ↦ rawStrideCriterion_proof (raw_of_innovation h)

end RokickiConstant.GapCarry
