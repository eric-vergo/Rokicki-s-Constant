/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LeastNonresidueLowTail
import research.LeastNonresidueMean

/-! # Erdős's mean of the least quadratic nonresidue over genuine prime moduli -/

open Finset Real Filter
open scoped Topology
namespace RokickiConstant.LeastNonresidueSieve

private theorem split_tail (X q L U : ℕ) : tailSum X q ≤
    middleSum X q L + middleSum X L U + tailSum X U := by
  classical
  let S := exceptional X q
  let T := S.filter (fun p ↦ ¬leastNonresidue p ≤ L)
  let f (p : ℕ) := (leastNonresidue p : ℝ)
  have hT : ∑ p ∈ T, f p ≤ middleSum X L U + tailSum X U := by
    rw [← sum_filter_add_sum_filter_not T (fun p ↦ leastNonresidue p ≤ U)]
    apply add_le_add
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ Nat.cast_nonneg _)
      intro p hp
      obtain ⟨ht,hu⟩ := mem_filter.mp hp
      obtain ⟨hs,hl⟩ := mem_filter.mp ht
      obtain ⟨hx,hP,ho,_⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hP,ho,by omega⟩,hu⟩
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ Nat.cast_nonneg _)
      intro p hp
      obtain ⟨ht,hu⟩ := mem_filter.mp hp
      obtain ⟨hx,hP,ho,_⟩ := mem_filter.mp (mem_filter.mp ht).1
      exact mem_filter.mpr ⟨hx,hP,ho,by omega⟩
  change ∑ p ∈ S, f p ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun p ↦ leastNonresidue p ≤ L),add_assoc]
  exact add_le_add_right hT _

/-- Uniform integrability of the genuine least nonsquares in prime-number-theorem scaling. -/
theorem eventually_small_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, tailSum X (oddPrime K)*log X/X < ε := by
  obtain ⟨K,hK⟩ := (tendsto_rankRemainder.eventually_lt_const
    (show 0 < ε/128 by positivity)).exists
  have hmid := tendsto_middle_tail logCutoff tendsto_logCutoff (by norm_num : (0:ℝ) ≤ 320)
    eventually_log_le_logCutoff
  refine ⟨K,?_⟩
  filter_upwards [low_tail_eventually K (show 0 < ε/4 by positivity),
    hmid.eventually_lt_const (show 0 < ε/4 by positivity),
    tendsto_high_tail.eventually_lt_const (show 0 < ε/4 by positivity),eventually_ge_atTop 1] with X hl hm hh hx
  have h := mul_le_mul_of_nonneg_right (split_tail X (oddPrime K) (logCutoff X) (Nat.nthRoot 9 X))
    (show 0 ≤ log X / X from div_nonneg (log_nonneg (by exact_mod_cast hx)) (Nat.cast_nonneg _))
  simp only [mul_div_assoc, add_mul] at h hl hm hh ⊢
  linarith only [h,hl,hm,hh,hK]

open LeastNonresidueMeanTargets in
private theorem discard_sum_le (X q k : ℕ) (hq : q < 2^k) :
    ∑ p ∈ (range X).filter (fun p ↦ p.Prime ∧ 2<p),
      ((leastNonresidue p:ℝ) - sectionValue k (leastNonresidue p)) ≤ tailSum X q := by
  classical
  let S := (range X).filter (fun p ↦ p.Prime ∧ 2<p)
  have hsub : S.filter (fun p ↦ q < leastNonresidue p) = exceptional X q := by
    ext p
    simp only [S,exceptional,mem_filter]
    tauto
  have H := sum_le_sum (s := S) (g := fun p ↦ if q < leastNonresidue p then (leastNonresidue p:ℝ) else 0)
    (fun p _ ↦ show (leastNonresidue p:ℝ) - sectionValue k (leastNonresidue p) ≤ _ by
      split_ifs with h
      · exact sub_le_self _ (Nat.cast_nonneg _)
      · have hr : leastNonresidue p < 2^k := by omega
        by_cases ht : leastNonresidue p = 2 <;> simp [sectionValue,Nat.mod_eq_of_lt hr,ht])
  rw [←sum_filter,hsub] at H
  exact H

/-- The full mean over odd prime moduli, with no conjectural or moment hypothesis. -/
theorem fullMean_proof : LeastNonresidueMeanTargets.fullMean := by
  apply LeastNonresidueMeanTargets.fullMean_iff_uniformTail.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_small_tail (show 0 < ε/2 by positivity)
  have hcnt := PNT.hasPrimeDensity_two_lt.eventually_const_lt (show (1/2:ℝ)<1 by norm_num)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hK.and hcnt)
  refine ⟨max A (oddPrime K),fun k hk X ↦ ?_⟩
  have hpow : k < 2^k := Nat.lt_two_pow_self
  have hq : oddPrime K < 2^k := by omega
  by_cases hx : A ≤ X
  · obtain ⟨hsmall,hlarge⟩ := hA X hx
    let P := (range X).filter (fun p ↦ p.Prime ∧ 2<p)
    have he : P.card = PNT.primeCount (2 < ·) X := by
      apply congrArg Finset.card
      ext p
      simp [P]
    change 1/2 < (PNT.primeCount (2 < ·) X : ℝ)*log X/X at hlarge
    rw [← he,mul_div_assoc] at hlarge
    rw [mul_div_assoc] at hsmall
    have hpos : 0 < (P.card:ℝ) := by
      by_contra! h
      have hz : (P.card:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
      norm_num [hz] at hlarge
    have hs : 0 < log X/X := by
      by_contra! h
      have hu := mul_nonpos_of_nonneg_of_nonpos hpos.le h
      linarith
    unfold LeastNonresidueMeanTargets.mean
    apply (div_lt_iff₀ hpos).2
    apply (discard_sum_le X _ k hq).trans_lt
    apply lt_of_mul_lt_mul_right (a := log X/X) _ hs.le
    have H := mul_lt_mul_of_pos_left hlarge hε
    rw [mul_assoc]
    linarith only [hsmall,H]
  · simp only [LeastNonresidueMeanTargets.mean]
    rw [sum_eq_zero,zero_div]
    · exact hε
    · intro p hp
      obtain ⟨hx',hP,hodd⟩ := mem_filter.mp hp
      let : Fact p.Prime := ⟨hP⟩
      have hlt := leastNonresidue_lt (p := p) (by omega)
      have hpX := mem_range.mp hx'
      have hr : leastNonresidue p < 2^k := by omega
      by_cases ht : leastNonresidue p = 2 <;> simp [LeastNonresidueMeanTargets.sectionValue,Nat.mod_eq_of_lt hr,ht]

/-- Conditional population restricted to primes at which two is a square. -/
theorem eligibleMean_proof : Tendsto LeastNonresidueMeanTargets.eligibleMean atTop
    (𝓝 (2*(ErdosPrimeSeries.primeSeries-1))) := LeastNonresidueMeanTargets.tendsto_eligibleMean fullMean_proof

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.fullMean_proof
#print axioms RokickiConstant.LeastNonresidueSieve.eligibleMean_proof
