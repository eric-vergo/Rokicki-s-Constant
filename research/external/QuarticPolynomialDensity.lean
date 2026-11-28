/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.IntegralPolynomialSplitting
import ErdosProblems.Erdos980.GoodPrimeBridge

/-! # Natural density of rational primes splitting a monic integral polynomial -/

namespace RokickiConstant.IntegralSplitting
open Polynomial Filter Erdos980 Erdos980.NaturalChebotarev
open scoped Topology

/-- Count using the strict cutoff used throughout the joint nonresidue law. -/
noncomputable def strictSplitCount (f : ℤ[X]) (X : ℕ) := by
  classical
  exact primeCount (SplitTransfer.IsCompletelySplit (FieldOf f)) X

private theorem strict_eq (f : ℤ[X]) (X : ℕ) (hx : 0 < X) :
    strictSplitCount f X = SplitTransfer.splitPrimeCount (FieldOf f) (X-1) := by
  classical
  unfold strictSplitCount primeCount SplitTransfer.splitPrimeCount
  symm
  apply Nat.subtype_card
  intro p
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hx,_,h⟩ ↦ ⟨h,by omega⟩,fun ⟨h,hx⟩ ↦ ⟨by omega,h.1,h⟩⟩

private theorem strict_split_ratio (f : ℤ[X]) :
    Tendsto (fun X ↦ (strictSplitCount f X : ℝ) / erdos980Scale X) atTop
      (𝓝 ((Module.finrank ℚ (FieldOf f) : ℝ)⁻¹)) := by
  have hd : (Module.finrank ℚ (FieldOf f) : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have H := ratio_tendsto_of_isEquivalent_const_mul (inv_ne_zero hd) eventually_pntMain_ne_zero
    (SplitTransfer.splitPrimeCount_isEquivalent (FieldOf f))
  have U := (H.comp (tendsto_sub_atTop_nat 1)).mul GoodPrimeBridge.erdos980Scale_sub_one_ratio_tendsto_one
  rw [mul_one] at U
  apply U.congr'
  filter_upwards [eventually_ge_atTop 1, (tendsto_sub_atTop_nat 1).eventually erdos980Scale_eventually_ne_zero]
    with X hX he
  rw [strict_eq f X (by omega)]
  change _ / erdos980Scale (X-1) * (erdos980Scale (X-1) / erdos980Scale X) = _
  field_simp

/-- Any predicate on rational primes agreeing with splitting of the reduction outside a
finite set has PNT-scaled density reciprocal to the degree of the splitting field. -/
theorem prime_ratio_of_reduction {f : ℤ[X]} (hf : f.Monic) (A : ℕ → Prop) [DecidablePred A]
    (hA : ∀ p, A p → p.Prime) (E : Set ℕ) (hE : E.Finite)
    (h : ∀ p, p.Prime → p ∉ E → ((reduction p f).Splits ↔ A p)) :
    Tendsto (fun X ↦ (primeCount A X : ℝ) / erdos980Scale X) atTop
      (𝓝 ((Module.finrank ℚ (FieldOf f) : ℝ)⁻¹)) := by
  classical
  obtain ⟨S,hS,hs⟩ := exists_finite_badPrimes_split_iff hf
  let B := SplitTransfer.IsCompletelySplit (FieldOf f)
  have hd : {p | ¬ (B p ↔ A p)}.Finite := by
    apply (hS.union hE).subset
    intro p hbad
    by_contra hn
    have hr : p ∉ S := fun e ↦ hn (Or.inl e)
    have he : p ∉ E := fun e ↦ hn (Or.inr e)
    by_cases hp : p.Prime
    · exact hbad ((hs hp hr).trans (h p hp he))
    · exact hbad ⟨fun hb ↦ (hp hb.1).elim,fun ha ↦ (hp (hA p ha)).elim⟩
  have hdif := (primeCount_sub_primeCount_isLittleO_of_finite B A hd).tendsto_div_nhds_zero
  have H := (strict_split_ratio f).sub hdif
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards with X
  change (primeCount B X : ℝ) / erdos980Scale X -
    (primeCount B X - primeCount A X : ℝ) / erdos980Scale X = _
  ring

end RokickiConstant.IntegralSplitting
