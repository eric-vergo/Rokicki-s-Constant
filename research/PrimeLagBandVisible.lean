/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandVisibleTargets
import research.PrimeLagBandSum
import research.PrimeLagAtom

/-! # Moving from Euler factors to divisor losses and offset height -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
open PrimeTupleSelberg

private theorem point_euler {q : ℕ} {S : Finset ℕ} (hq : 0 < q)
    (hp : ∀ p ∈ S, Nat.Prime p) (hd : ∀ p ∈ S, p ∣ q) :
    ∏ p ∈ S, (p:ℝ)/(p-1) ≤ tripleLoss q^2 := by
  have h₁ : period S ∣ q := Nat.modEq_zero_iff_dvd.mp
    (period_congr hp (fun p h ↦ Nat.modEq_zero_iff_dvd.mpr (hd p h)))
  refine le_trans ?_ (pow_le_pow_left₀ (loss_nonneg _) (loss_dvd hq h₁) 2)
  refine le_trans ?_ (atomBoundLaw_proof _ (period_squarefree hp)).1
  rw [period_totient hp,period,Nat.cast_prod,Nat.cast_prod,prod_div_distrib]
  exact le_of_eq (congrArg (_ / ·) (prod_congr rfl fun p h ↦ by
    rw [Nat.cast_sub (hp _ h).one_le,Nat.cast_one]))

theorem jointPointLaw_proof : jointPointLaw := by
  obtain ⟨C,hC,k,h⟩ := jointSumLaw_proof
  refine ⟨C,hC,2*k,fun y hy m σ hσ a q hq hv ↦ ?_⟩
  let S := (allPrimes y).filter (· ∣ q)
  have hp (p) (h : p ∈ S) := all_prime _ (mem_filter.mp h).1
  have hu (e : ℕ → Label m) : |event (allPrimes y) e a| ≤ 1 := by
    rw [event_eq all_prime]
    split <;> norm_num
  have h₁ := h y hy m σ hσ Unit univ (fun _ ↦ 1) (fun _ ↦ a) S (filter_subset ..)
    (fun _ _ _ p h₀ hv₀ ↦ mem_filter.mpr ⟨h₀,hv p h₀ hv₀⟩)
    1 zero_le_one (by simpa using hu)
  simp only [Fintype.sum_unique,one_mul,mul_one] at h₁
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  rw [pow_mul]
  refine h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_
    (point_euler hq hp (fun p h ↦ (mem_filter.mp h).2)) _) (by positivity))
  rw [← euler_formula hp]
  exact (euler_pos hp).le

theorem visible_le {H m p : ℕ} {a : Fin m → ℕ} (ha : Function.Injective a)
    (hr : ∀ i, a i ∈ Ioc 0 H) (hv : visibleAt a p) : p ≤ H := by
  rcases hv with ⟨i,hi⟩|⟨i,j,hij,h⟩
  · exact (Nat.le_of_dvd (mem_Ioc.mp (hr i)).1 hi).trans (mem_Ioc.mp (hr i)).2
  by_contra! hgt
  have hi := (mem_Ioc.mp (hr i)).2.trans_lt hgt
  have hj := (mem_Ioc.mp (hr j)).2.trans_lt hgt
  exact hij (ha (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h))

theorem jointHeightLaw_proof : jointHeightLaw := by
  obtain ⟨C,hC,k,h⟩ := jointSumLaw_proof
  obtain ⟨M,hM,h₁⟩ := primeTestMassLaw_proof
  refine ⟨C*M^k,by positivity,k,fun y hy m σ hσ H hH ι T w a ha U hU hu ↦ ?_⟩
  let S := allPrimes y ∩ allPrimes H
  have hS : S ⊆ allPrimes H := inter_subset_right
  have hv (i) (hi : i ∈ T) (hw : w i ≠ 0) (p) (hp : p ∈ allPrimes y)
      (hv₀ : visibleAt (a i) p) : p ∈ S := by
    obtain ⟨hi',hr⟩ := ha i hi hw
    have hp' := all_prime _ hp
    exact mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hp'.two_le,visible_le hi' hr hv₀⟩,hp'⟩⟩
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have he (p) (hp : p ∈ allPrimes H) : 1 ≤ (p:ℝ)/(p-1) := by
    have hd : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (all_prime _ hp).one_lt)
    exact (one_le_div hd).mpr (sub_le_self _ zero_le_one)
  have hn (p) (hp : p ∈ S) := zero_le_one.trans (he p (hS hp))
  have ht := (Finset.prod_le_prod_of_subset_of_one_le hS hn (fun p hp _ ↦ he p hp)).trans (h₁ H hH).2
  refine (h y hy m σ hσ ι T w a S inter_subset_left hv U hU hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (prod_nonneg hn) ht k)
    (by positivity : 0 ≤ C*(log y)^(4-m)*U)).trans_eq ?_
  rw [mul_pow]
  ring

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.jointPointLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Band.jointHeightLaw_proof
