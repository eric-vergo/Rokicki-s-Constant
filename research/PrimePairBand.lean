/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimePairLoss
import research.PrimePairUniform
import research.GapIntensityLimit

/-! # Nonconcentration of prime gaps around the mean and a one-sided criterion -/

open Finset Filter Real Topology
namespace RokickiConstant.PrimeTupleSelberg
open PNT GapCarry PrimeGapDensity

private theorem band_offsets {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hx' : 2 / δ^2 < x) :
    ∃ a b : ℕ, a ≤ b ∧ ((b-a : ℕ) : ℝ) + √(b:ℝ) ≤ 4*δ*x ∧
      ∀ d : ℕ, |(d:ℝ) / x - 1| < δ → d ∈ Ioc a b := by
  let a := ⌊(1-δ)*x⌋₊
  let b := ⌊(1+δ)*x⌋₊
  have hab : a ≤ b := Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  have hk := (div_lt_iff₀ (by positivity)).mp hx'
  have h₁ : 1 ≤ δ*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hd') (mul_pos hd hx).le]
  have ha : (1-δ)*x < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : (b:ℝ) ≤ (1+δ)*x := Nat.floor_le (by positivity)
  have hs : √(b:ℝ) ≤ δ*x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [mul_lt_mul_of_pos_right hk hx,
      mul_le_mul_of_nonneg_right hd' hx.le]⟩
  refine ⟨a,b,hab,?_,?_⟩
  · rw [Nat.cast_sub hab]
    linarith
  intro d h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have h₃ := (lt_div_iff₀ hx).mp (show 1-δ < (d:ℝ)/x by linarith)
  have h₄ := (div_lt_iff₀ hx).mp (show (d:ℝ)/x < 1+δ by linarith)
  exact mem_Ioc.mpr ⟨by exact_mod_cast (Nat.floor_le
    (mul_nonneg (sub_nonneg.mpr hd') hx.le)).trans_lt h₃, Nat.le_floor h₄.le⟩

private theorem gap_count_le (N : ℕ) (J : Finset ℕ) :
    ((Ico N (2*N)).filter fun i ↦ blockNumerator i 1 ∈ J).card ≤
      ∑ d ∈ J, primeCount (fun p ↦ (p+d).Prime) (allPrime (2*N)) := by
  refine le_trans ?_ (primeCount_exists_le J (fun d p ↦ (p+d).Prime) _)
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  unfold primeCount
  refine card_le_card_of_injOn allPrime ?_ (Set.injOn_of_injective hm.injective)
  intro i hi
  obtain ⟨hi,hd⟩ := mem_filter.mp hi
  simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
  refine ⟨hm (mem_Ico.mp hi).2, Nat.prime_nth_prime _, blockNumerator i 1, hd, ?_⟩
  have he : blockNumerator i 1 = allPrime (i+1) - allPrime i := by simp [blockNumerator]
  rw [he, Nat.add_sub_of_le (hm (Nat.lt_succ_self _)).le]
  exact Nat.prime_nth_prime _

private theorem prime_at_double :
    ∀ᶠ N : ℕ in atTop, (allPrime (2*N) : ℝ) ≤ 4*N*log N := by
  have ht : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ by simp only [id_eq]; omega) tendsto_id
  have hr : Tendsto (fun n : ℕ ↦ ((2*n : ℕ) : ℝ) / n) atTop (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast
    field_simp
  have h := scale_transport prime_scale ht (by norm_num) hr
  filter_upwards [h.eventually_le_const (by norm_num : (2:ℝ)<4),
    eventually_gt_atTop 1] with n hn hn'
  have hx := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn')
  simpa only [mul_assoc] using (div_le_iff₀ (by positivity)).mp hn

theorem narrowBandLaw_proof : narrowBandLaw := by
  obtain ⟨C,hC,hpair⟩ := uniformPairLaw_proof
  obtain ⟨A,hA,hloss⟩ := pairLossLaw_proof
  let δ := min 1 (1/(32*C*A))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_left _ _
  have hδ : δ * (32*C*A) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hd,hd',?_⟩
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ht : Tendsto (fun n : ℕ ↦ allPrime (2*n)) atTop atTop :=
    hm.tendsto_atTop.comp (tendsto_atTop_mono (f := id) (fun n ↦ by simp only [id_eq]; omega)
      tendsto_id)
  filter_upwards [ht.eventually hpair, prime_at_double, eventually_gt_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop
      (2/δ^2)] with N hp hX hn hl
  have hn' : 1 < (N:ℝ) := by exact_mod_cast hn
  let X := allPrime (2*N)
  have hx : 0 < log N := log_pos hn'
  obtain ⟨a,b,hab,hu,he⟩ := band_offsets hx hd hd' hl
  have hle : log N ≤ log X := log_le_log (by positivity)
    (Nat.cast_le.mpr ((show N ≤ 2*N by omega).trans (hm.id_le _)))
  let S := (Ico N (2*N)).filter fun i ↦ |(blockNumerator i 1:ℝ) / log N - 1| < δ
  have hcnt : S.card ≤ ∑ d ∈ Ioc a b, primeCount (fun p ↦ (p+d).Prime) X :=
    by
      refine le_trans ?_ (gap_count_le N (Ioc a b))
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, he _ (mem_filter.mp hi).2⟩
  have ht' : (S.card:ℝ) * log N^2 ≤ C * X * (A * (4*δ*log N)) := by
    calc
      _ ≤ ((∑ d ∈ Ioc a b, primeCount (fun p ↦ (p+d).Prime) X : ℕ) : ℝ) * log X^2 :=
        mul_le_mul (Nat.cast_le.mpr hcnt) (pow_le_pow_left₀ hx.le hle _) (by positivity)
          (by positivity)
      _ ≤ C * X * ∑ d ∈ Ioc a b, pairLoss d := by
        rw [Nat.cast_sum, sum_mul, mul_sum]
        exact sum_le_sum fun d hd ↦ hp d (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hloss a b hab).trans
        (mul_le_mul_of_nonneg_left hu hA.le)) (by positivity)
  have hx' := ht'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hC.le)
    (by positivity))
  suffices 2 * (S.card:ℝ) ≤ N by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show 0 < log N ^ 2 by positivity)
  linarith only [hx', mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ N*log N^2)]

theorem gapDeviation_proof : gapDeviation := by
  obtain ⟨δ,hd,hd',hh⟩ := narrowBandLaw_proof
  refine ⟨δ/2, by positivity, ?_⟩
  filter_upwards [hh] with N hN
  let g i := |(blockNumerator i 1 : ℝ) / log N - 1|
  let S := Ico N (2*N)
  let T := S.filter fun i ↦ ¬g i < δ
  have ht : N ≤ 2 * T.card := by
    have hs := card_filter_add_card_filter_not (s := S) (p := fun i ↦ g i < δ)
    have hc : S.card = N := by simp only [S,Nat.card_Ico]; omega
    change 2 * (S.filter fun i ↦ g i < δ).card ≤ N at hN
    unfold T
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ ↦ le_min zero_le_one (abs_nonneg _)) : (∑ i ∈ T, min 1 (g i)) ≤ _)
  have hu := sum_le_sum (s := T) (fun i hi ↦
    le_min hd' (le_of_not_gt (mem_filter.mp hi).2) : ∀ i ∈ T, δ ≤ min 1 (g i))
  rw [sum_const, nsmul_eq_mul] at hu
  refine le_trans ?_ hu
  have ht' : (N:ℝ) ≤ 2*T.card := by exact_mod_cast ht
  linarith [mul_le_mul_of_nonneg_left ht' hd.le]

theorem irrational_of_weighted_counts
    (h : ∀ b : ℕ, 0 < b → ∃ᶠ k : ℕ in atTop, ∃ (L : ℕ → ℕ) (δ : ℝ), 0 < δ ∧
      Tendsto (fun N ↦ (L N : ℝ) / N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ log N / 2^L N) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
        weightedCount b N (L N) k (log N) ≤
          (1 - 1 / 2^k - δ)*weightMass b N (L N) k (log N) + ε*N) :
    Irrational ErdosPrimeSeries.primeSeries :=
  intensityCriterion_proof gapDeviation_proof h

end RokickiConstant.PrimeTupleSelberg
