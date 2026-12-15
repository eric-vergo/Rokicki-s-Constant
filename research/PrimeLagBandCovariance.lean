/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandCovarianceTargets
import research.PrimeLagBandCollect
import research.PrimeLagBandClass
import research.RaceCorrelation
import research.RamanujanRace

/-! # Mixed and squared band tests have the same correlation -/

open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag.Band

variable {y d : ℕ}

private theorem uncollect (hy : 1 ≤ y) (f : ℕ → ℝ) :
    ∑ d ∈ moduli y, divWeight y d * f d = ∑ r ∈ support y,
      ((μ r:ℝ)/r.totient) * ∑ d ∈ r.divisors, ((d:ℝ)*μ (r/d)) * f d := by
  simp only [divWeight,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := moduli y)]
  refine sum_congr rfl fun r hr ↦ ?_
  have h := support_mem hy hr
  have h₁ := member_mod h
  have he : (moduli y).filter (· ∣ r) = r.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2,h₁.1.ne'⟩,fun hd ↦ ⟨mem_filter.mpr
      ⟨sf_down (mem_filter.mp h).1 hd.1,hd.1.trans h₁.2.2.2⟩,hd.1⟩⟩
  rw [← sum_filter,he,mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [beta_eq h₁.2.2.1 (Nat.dvd_of_mem_divisors hd),mul_assoc]

private theorem one_density (hd : d ∈ moduli y) (h : ℕ) :
    average true (period (allPrimes y)) (fun u ↦ if d ∣ u+h then 1 else 0) =
      reducedDensity d h := by
  have hm := (member_mod hd).1
  let v := orient d false h
  have ht (u : ℕ) : d ∣ u+h ↔ u ≡ v [MOD d] := by
    have hv := orient_sum hm (dvd_refl d) h
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun e ↦ Nat.ModEq.add_right_cancel' h (e.trans hv.symm),
      fun e ↦ (e.add_right _).trans hv⟩
  simp_rw [ht]
  rw [restrictMeanLaw_proof _ all_prime _ (member_mod hd).2.2.2 _ (by
    intro i j hij
    exact if_congr ⟨fun e ↦ hij.symm.trans e, fun e ↦ hij.trans e⟩ rfl rfl)]
  unfold reducedDensity
  split
  · exact unit_class hm (orient_unit hm ‹_› false)
  rename_i hn
  rw [average,sum_eq_zero,zero_div]
  intro u hu
  refine if_neg fun e ↦ hn ?_
  have hc : u.Coprime d := (mem_filter.mp hu).2
  have hv : v.Coprime d := Nat.coprime_iff_gcd_eq_one.mpr (e.gcd_eq.symm.trans hc.gcd_eq_one)
  exact (Nat.coprime_mul_iff_right.mp hv.symm).1

private theorem one_corr (hy : 1 ≤ y) (h : ℕ) :
    anchorMean y (fun _ : Fin 1 ↦ h) = corr y h := by
  unfold anchorMean average
  simp only [Fin.prod_univ_one,collect_divisors hy]
  rw [sum_comm,sum_div]
  refine Eq.trans (b := ∑ d ∈ moduli y, divWeight y d * reducedDensity d h) ?_ ?_
  · refine sum_congr rfl fun d hd ↦ ?_
    rw [← one_density hd,average,← mul_sum,mul_div_assoc]
  rw [uncollect hy]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [reduced_ramanujan (member_mod (support_mem hy hr)).2.2.1,← mul_assoc,← sq,div_pow]

private theorem two_corr (hy : 1 ≤ y) (h : ℕ) :
    ∑ d ∈ moduli y, divWeight y d *
      ∑ e ∈ moduli y, divWeight y e * crtDensity d e h = corr y h := by
  simp_rw [uncollect hy]
  refine sum_congr rfl fun r hr ↦ ?_
  simp only [mul_sum]
  rw [sum_comm]
  have hm := (member_mod (support_mem hy hr)).1
  have aux (s) (hs : s ∈ support y) := crt_orthogonality r s h hm
    (member_mod (support_mem hy hs)).1
  rw [sum_eq_single_of_mem _ hr]
  · have he := aux r hr
    rw [if_pos rfl] at he
    rw [← he]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  intro s hs hne
  have he := aux s hs
  rw [if_neg hne] at he
  rw [← mul_zero (((μ r:ℝ)/r.totient) * ((μ s:ℝ)/s.totient)),← he]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem covarianceLaw_proof : covarianceLaw := by
  intro y hy
  have hy' : 1 ≤ y := by omega
  refine ⟨?_,fun h ↦ ⟨one_corr hy' h,two_corr hy' h⟩⟩
  rw [test_expand,corr,support,sum_image part_unique]
  refine sum_congr rfl fun s hs ↦ ?_
  have hp (p) (h : p ∈ selected s) := all_prime _ (selected_sub hs h)
  have hm := (period_squarefree hp).ne_zero.bot_lt
  rw [← diag_prod hp,ramanujan_zero hm,sq ((period (selected s)).totient:ℝ),
    div_mul_eq_div_div]
  exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr hm).ne')

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.covarianceLaw_proof
