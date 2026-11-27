/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErdosPrimeSeries
import research.LeastNonresidueLowRank
import research.LeastNonresidueMiddleTail

/-! # First-moment control up to a logarithmic cutoff -/

open Finset Real Filter
open scoped Topology
namespace RokickiConstant.LeastNonresidueSieve

noncomputable def rankWeight (n : ℕ) : ℝ := oddPrime n / (2:ℝ)^(n+1)

/-- Majorant for the contribution of low ranks after the Kth odd-prime test. -/
noncomputable def rankRemainder (K : ℕ) : ℝ :=
  (∑' n, rankWeight n) - ∑ n ∈ range K, rankWeight n

private theorem weight_summable : Summable rankWeight := by
  have H := ((summable_nat_add_iff 1).mpr ErdosPrimeSeries.summable_primeSeries).mul_right 2
  apply H.congr
  intro n
  change _ / (2:ℝ)^((n+1)+1)*2 = oddPrime n / (2:ℝ)^(n+1)
  unfold oddPrime
  rw [pow_succ]; ring

theorem tendsto_rankRemainder : Tendsto rankRemainder atTop (𝓝 0) := by
  unfold rankRemainder
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' n, rankWeight n)).sub
    weight_summable.hasSum.tendsto_sum_nat

private theorem partial_rank_le (T : Finset ℕ) {K : ℕ} (h : ∀ n ∈ T, K ≤ n) :
    ∑ n ∈ T, rankWeight n ≤ rankRemainder K := by
  have hd : Disjoint T (range K) := disjoint_left.mpr fun n hn hq ↦ (not_lt.mpr (h n hn)) (mem_range.mp hq)
  have H := weight_summable.sum_le_tsum (T ∪ range K) (fun i _ ↦ by dsimp [rankWeight]; positivity)
  rw [sum_union hd] at H
  unfold rankRemainder
  linarith

/-- The main term for the low first moment has a summable rank tail. -/
theorem lowSum_bound (K L X : ℕ) (hX : 1<X) (hL : 160*(L:ℝ) ≤ log X) :
    middleSum X (oddPrime K) L ≤ (32*X/log X)*rankRemainder K +
      3*((Nat.nthRoot 16 X:ℝ)+1)^5*(L+1)^2 := by
  classical
  let T := (range (L+1)).filter fun n ↦ K ≤ n ∧ oddPrime n ≤ L
  let S := (exceptional X (oddPrime K)).filter fun p ↦ leastNonresidue p ≤ L
  let z : ℝ := Nat.nthRoot 16 X
  have hdom (p : ℕ) (hp : p ∈ S) : (leastNonresidue p : ℝ) ≤
      ∑ n ∈ T, if p ∈ rankPopulation X n then (oddPrime n : ℝ) else 0 := by
    obtain ⟨h₁,hpL⟩ := mem_filter.mp hp
    obtain ⟨hx,hP,ho,hK⟩ := mem_filter.mp h₁
    let : Fact p.Prime := ⟨hP⟩
    have h3 : 3 ≤ leastNonresidue p := by
      have := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le K)
      omega
    obtain ⟨n,hn⟩ := exists_oddPrime_eq (prime_leastNonresidue (p := p) (by omega)) h3
    have hnK : K < n := oddPrime_strictMono.lt_iff_lt.mp (hn ▸ hK)
    have hnL : n ≤ L := (oddPrime_strictMono.id_le n).trans (hn ▸ hpL)
    have ht : n ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),hnK.le,hn ▸ hpL⟩
    have hr : p ∈ rankPopulation X n := mem_filter.mpr ⟨hx,hP,ho,hn.symm⟩
    have H := single_le_sum (s := T) (f := fun i ↦ if p ∈ rankPopulation X i then (oddPrime i : ℝ) else 0)
      (fun i _ ↦ by split_ifs <;> positivity) ht
    simpa [hr,hn] using H
  have hc (n : ℕ) : (∑ p ∈ S, if p ∈ rankPopulation X n then (oddPrime n : ℝ) else 0) ≤
      (oddPrime n : ℝ)*(rankPopulation X n).card := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    gcongr
    exact fun _ hp ↦ (mem_filter.mp hp).2
  have hp (n : ℕ) (hn : n ∈ T) :
      (oddPrime n:ℝ)*(rankPopulation X n).card ≤ (32*X/log X)*rankWeight n +
        (L:ℝ)*(3*(z+1)^5) := by
    obtain ⟨_,_,hv⟩ := mem_filter.mp hn
    have hval : (oddPrime n:ℝ) ≤ L := by exact_mod_cast hv
    have H := mul_le_mul_of_nonneg_left (rankPopulation_card_le (N := n) hX (by linarith))
      (Nat.cast_nonneg (oddPrime n) (α := ℝ))
    calc
      _ ≤ _ := H
      _ = (32*X/log X)*rankWeight n + (oddPrime n:ℝ)*(3*(z+1)^5) := by
        unfold rankWeight
        ring
      _ ≤ _ := by gcongr
  have hmain := partial_rank_le T (fun n hn ↦ (mem_filter.mp hn).2.1)
  have hcard : (T.card:ℝ) ≤ L+1 := by exact_mod_cast (card_le_card (filter_subset _ _) :
    T.card ≤ (range (L+1)).card).trans_eq (card_range _)
  have H := sum_le_sum (s := S) hdom
  rw [sum_comm] at H
  apply H.trans ((sum_le_sum fun n hn ↦ (hc n).trans (hp n hn)).trans _)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity)) _
  calc
    _ ≤ (L+1:ℝ)*(L*(3*(z+1)^5)) := by gcongr
    _ ≤ _ := by
      have hpos := mul_nonneg (by positivity : (0:ℝ) ≤ (L:ℝ)+1) (by positivity : (0:ℝ) ≤ 3*(z+1)^5)
      nlinarith only [hpos]

/-- Heights of logarithmic order at which the uniform residue-class estimate applies. -/
noncomputable def logCutoff (X : ℕ) : ℕ := ⌊log X/160⌋₊

theorem tendsto_logCutoff : Tendsto logCutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))

theorem eventually_log_le_logCutoff : ∀ᶠ X : ℕ in atTop, log X ≤ 320*(logCutoff X:ℝ) := by
  filter_upwards [tendsto_logCutoff.eventually_ge_atTop 1] with X h
  have ht := Nat.lt_floor_add_one (log X/160)
  change log X/160 < (logCutoff X:ℝ)+1 at ht
  have h' : 1 ≤ (logCutoff X:ℝ) := by exact_mod_cast h
  linarith

/-- For each K the normalized first moment from the Kth odd prime to the logarithmic
cutoff is eventually bounded by its summable rank majorant and any positive error. -/
theorem low_tail_eventually (K : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    middleSum X (oddPrime K) (logCutoff X)*log X/X < 32*rankRemainder K + ε := by
  have hlog : Tendsto (fun X : ℝ ↦ (log X)^3/sqrt X) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using (isLittleO_log_rpow_rpow_atTop 3
      (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have hh := ((hlog.comp tendsto_natCast_atTop_atTop).const_mul 384).eventually_lt_const
    (show (384:ℝ)*0 < ε by simpa using hε)
  have hg : Tendsto (fun X : ℕ ↦ Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh,hg.eventually_ge_atTop 1,eventually_ge_atTop 2] with X he hl hx
  let L := logCutoff X
  let z := Nat.nthRoot 16 X
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hlg : 0 < log X := by linarith
  have hL : (L:ℝ) ≤ log X/160 := Nat.floor_le (by positivity)
  have hsize : 160*(L:ℝ) ≤ log X := by linarith
  have h₁ := lowSum_bound K L X (by omega) hsize
  have hz : 0 < z := (Nat.le_nthRoot_iff (by decide : 16 ≠ 0)).2 (by simpa using (show 1 ≤ X by omega))
  have hz' : 1 ≤ (z:ℝ) := by exact_mod_cast hz
  have hpow : ((z:ℝ)^5)^2 ≤ X := by
    have H := (Nat.pow_le_pow_right hz (by decide : 10 ≤ 16)).trans
      (Nat.pow_nthRoot_le (n := 16) (a := X) (.inl (by decide)))
    exact_mod_cast (show (z^5)^2 ≤ X by rwa [←pow_mul])
  have hrad := Real.le_sqrt_of_sq_le hpow
  have hpow' : ((z:ℝ)+1)^5 ≤ 32*sqrt X := by
    calc
      _ ≤ (2*(z:ℝ))^5 := by gcongr; linarith
      _ = 32*(z:ℝ)^5 := by ring
      _ ≤ _ := by gcongr
  have hL' : ((L:ℝ)+1)^2 ≤ (2*log X)^2 := by gcongr; linarith
  have hrem : 3*((z:ℝ)+1)^5*((L:ℝ)+1)^2 ≤ 384*sqrt X*(log X)^2 := by
    calc
      _ ≤ 3*(32*sqrt X)*(2*log X)^2 := by gcongr
      _ = _ := by ring
  have hsqrt := Real.sq_sqrt hx'.le
  have hs0 := Real.sqrt_pos.mpr hx'
  change 384*((log X)^3 / sqrt X) < ε at he
  calc
    _ ≤ ((32*X/log X)*rankRemainder K+384*sqrt X*(log X)^2)*log X/X := by
      gcongr
      exact h₁.trans (add_le_add_right hrem _)
    _ = 32*rankRemainder K + 384*((log X)^3/sqrt X) := by
      field_simp
      linear_combination 384*(log X)^3*hsqrt
    _ < _ := by linarith

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.lowSum_bound
