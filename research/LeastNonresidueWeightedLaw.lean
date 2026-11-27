/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LeastNonresidueFullMean

/-! # Weighted total-variation convergence for the least quadratic nonresidue -/

open Finset Filter
open scoped Topology
namespace RokickiConstant.LeastNonresidueSieve
open LeastNonresidueMeanTargets

/-- Empirical frequency of zero-based rank t among all odd primes below X. -/
noncomputable def rankFrequency (X t : ℕ) : ℝ :=
  (PNT.primeCount (fun p ↦ 2<p ∧ leastNonresidueIndex p = t) X : ℝ) / PNT.primeCount (2<·) X

private noncomputable def pval (t : ℕ) := Nat.nth Nat.Prime t

private theorem empirical_hasSum (g : ℕ → ℝ) (X : ℕ) :
    HasSum (fun t ↦ g (pval t)*rankFrequency X t) (mean g X) := by
  classical
  let P := (range X).filter (fun p ↦ p.Prime ∧ 2<p)
  have hpop : P.card = PNT.primeCount (2<·) X := by
    apply congrArg Finset.card; ext p; simp [P]
  have hcount (t : ℕ) : (P.filter (fun p ↦ leastNonresidueIndex p=t)).card =
      PNT.primeCount (fun p ↦ 2<p ∧ leastNonresidueIndex p=t) X := by
    apply congrArg Finset.card; ext p; simp [P,and_assoc]
  have ht (t : ℕ) : ∑ p ∈ P, (if leastNonresidueIndex p = t then g (leastNonresidue p) else 0) =
      g (pval t)*(P.filter (fun p ↦ leastNonresidueIndex p = t)).card := by
    rw [←sum_filter]
    calc
      _ = ∑ _p ∈ P.filter (fun p ↦ leastNonresidueIndex p = t), g (pval t) := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨hP,hr⟩ := mem_filter.mp hp
        obtain ⟨_,hprime,ho⟩ := mem_filter.mp hP
        let : Fact p.Prime := ⟨hprime⟩
        rw [← nth_leastNonresidueIndex (p := p) (by omega),hr,pval]
      _ = _ := by simp [mul_comm]
  have H := hasSum_sum (s := P) (f := fun p t ↦ if leastNonresidueIndex p = t then g (leastNonresidue p) else 0)
    (fun p _ ↦ by simpa only [eq_comm] using (hasSum_ite_eq (leastNonresidueIndex p) (g (leastNonresidue p))))
  have H' := H.div_const (P.card:ℝ)
  convert H' using 1
  · ext t
    rw [ht,rankFrequency,←hpop,←hcount]
    ring
  · rfl

/-- The first-moment equality upgrades each fixed-rank frequency to a simultaneous
bound over every prime value, with weight equal to that prime. -/
theorem tendsto_weightedVariation : Tendsto (fun X : ℕ ↦ ∑' t,
    (Nat.nth Nat.Prime t : ℝ)*|rankFrequency X t - 1/(2:ℝ)^(t+1)|) atTop (𝓝 0) := by
  let a (X t : ℕ) := (pval t : ℝ)*rankFrequency X t
  let b (t : ℕ) := (pval t : ℝ)/(2:ℝ)^(t+1)
  have ha (X t : ℕ) : 0 ≤ a X t := by dsimp [a,rankFrequency]; positivity
  have hb (t : ℕ) : 0 ≤ b t := by dsimp [b]; positivity
  have hA (X : ℕ) : HasSum (a X) (mean Nat.cast X) := empirical_hasSum Nat.cast X
  have hB : HasSum b ErdosPrimeSeries.primeSeries := ErdosPrimeSeries.hasSum_primeSeries
  have ht (t : ℕ) : Tendsto (fun X ↦ a X t) atTop (𝓝 (b t)) := by
    simpa [a,b,rankFrequency,one_div_pow,div_eq_mul_inv] using
      (PNT.tendsto_leastNonresidueIndex t).const_mul (pval t : ℝ)
  have hmin := tendsto_tsum_of_dominated_convergence (f := fun X t ↦ min (a X t) (b t))
    (g := b) hB.summable (fun t ↦ by simpa using (ht t).min (tendsto_const_nhds (x := b t)))
    (Eventually.of_forall (fun X t ↦ by rw [Real.norm_of_nonneg (le_min (ha ..) (hb _))]; exact min_le_right ..))
  rw [hB.tsum_eq] at hmin
  have hlim := (fullMean_proof.add (tendsto_const_nhds (x := ErdosPrimeSeries.primeSeries))).sub (hmin.const_mul 2)
  rw [show ErdosPrimeSeries.primeSeries+ErdosPrimeSeries.primeSeries-2*ErdosPrimeSeries.primeSeries=0 by ring] at hlim
  refine hlim.congr fun X ↦ ?_
  have hs := Summable.of_nonneg_of_le (fun t ↦ le_min (ha X t) (hb t)) (fun t ↦ min_le_right (a X t) (b t)) hB.summable
  rw [←(hA X).tsum_eq,←hB.tsum_eq,←(hA X).summable.tsum_add hB.summable,
    ←tsum_mul_left,←((hA X).summable.add hB.summable).tsum_sub (hs.mul_left 2)]
  apply tsum_congr
  intro t
  rw [show (Nat.nth Nat.Prime t : ℝ)*|rankFrequency X t - 1/(2:ℝ)^(t+1)| = |a X t - b t| by
    change (pval t:ℝ)*_ = _
    rw [← abs_of_nonneg (Nat.cast_nonneg (pval t) : (0:ℝ) ≤ _) , ← abs_mul]
    congr 1
    unfold a b pval
    ring]
  rcases le_total (a X t) (b t) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- A single bound valid simultaneously for every real statistic dominated in absolute
value by the prime. It gives the limit even when the statistic is unbounded. -/
theorem mean_statistic_error (g : ℕ → ℝ) (hg : ∀ p, p.Prime → |g p| ≤ p) (X : ℕ) :
    |mean g X - ∑' t, g (Nat.nth Nat.Prime t)/(2:ℝ)^(t+1)| ≤
      ∑' t, (Nat.nth Nat.Prime t : ℝ)*|rankFrequency X t - 1/(2:ℝ)^(t+1)| := by
  let e (t : ℕ) := rankFrequency X t
  let b (t : ℕ) := 1/(2:ℝ)^(t+1)
  have he (t : ℕ) : 0 ≤ e t := by dsimp [e,rankFrequency]; positivity
  have hb (t : ℕ) : 0 ≤ b t := by dsimp [b]; positivity
  have ht (t : ℕ) := hg (pval t) (Nat.prime_nth_prime t)
  have ha := (empirical_hasSum Nat.cast X).summable
  have hr : Summable (fun t ↦ (pval t:ℝ)*b t) := by
    simpa [pval,b,div_eq_mul_inv] using ErdosPrimeSeries.summable_primeSeries
  have hv : Summable (fun t ↦ (pval t:ℝ)*|e t-b t|) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ by positivity) _ (ha.add hr)
    intro t
    change _ ≤ (pval t:ℝ)*e t+(pval t:ℝ)*b t
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [abs_le]
    constructor <;> linarith [he t,hb t]
  have hs : Summable (fun t ↦ g (pval t)*b t) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ hr
    intro t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb t)]
    exact mul_le_mul_of_nonneg_right (ht t) (hb t)
  have heq : (mean g X - ∑' t, g (Nat.nth Nat.Prime t)/(2:ℝ)^(t+1)) =
      ∑' t, (g (pval t)*e t - g (pval t)*b t) := by
    rw [((empirical_hasSum g X).summable.tsum_sub hs), (empirical_hasSum g X).tsum_eq]
    congr 1
    apply tsum_congr
    intro t
    simp [pval,b,div_eq_mul_inv]
  rw [heq,←Real.norm_eq_abs]
  have H := norm_tsum_le_tsum_norm (((empirical_hasSum g X).summable.sub hs).norm)
  apply H.trans
  apply Summable.tsum_le_tsum _ ((empirical_hasSum g X).summable.sub hs).norm hv
  intro t
  rw [← mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (ht t) (abs_nonneg _)

/-- Limiting mean for every real statistic of at most linear growth on prime values. -/
theorem tendsto_mean_statistic (g : ℕ → ℝ) (hg : ∀ p, p.Prime → |g p| ≤ p) :
    Tendsto (mean g) atTop (𝓝 (∑' t, g (Nat.nth Nat.Prime t)/(2:ℝ)^(t+1))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_weightedVariation.eventually_lt_const hε] with X hX
  exact (mean_statistic_error g hg X).trans_lt hX

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.tendsto_weightedVariation
