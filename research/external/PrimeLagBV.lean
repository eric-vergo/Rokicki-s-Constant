/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTargets
import BoundedGaps.BombieriVinogradov.Proof.MainTheorem

/-! # Unweighted progression errors at the two endpoints of an odd-prime shell -/

open Finset Filter Real Topology BoundedGaps.Maynard
namespace RokickiConstant.MarkedMoments.Lag

private theorem residue_bound (x q a : ℕ) (hq : 0 < q) (ha : q.Coprime a) :
    progressionDiscrepancy x q a ≤ maxProgressionDiscrepancy x q := by
  unfold maxProgressionDiscrepancy
  rw [dif_pos hq]
  have hm : a % q ∈ coprimeResidues q := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_⟩
    rwa [Nat.Coprime, ← Nat.gcd_rec]
  simpa only [progressionDiscrepancy,primeCountUpTo,Nat.mod_mod] using
    (le_sup' (progressionDiscrepancy x q) hm)

private theorem disc_nonneg (x q : ℕ) : 0 ≤ maxProgressionDiscrepancy x q := by
  by_cases h : 0 < q
  · exact (abs_nonneg _).trans (residue_bound x q 1 h (Nat.coprime_one_right _))
  · simp [maxProgressionDiscrepancy,h]

private theorem interval_sum (y z : ℕ) (hy : 0 < y) (hz : y ≤ z) (f : ℕ → ℝ) :
    ∑ p ∈ intervalPrimes y z, f p =
      (∑ p ∈ (range (z-1+1)).filter Nat.Prime, f p) -
      ∑ p ∈ (range (y-1+1)).filter Nat.Prime, f p := by
  simp only [show z-1+1=z by omega,show y-1+1=y by omega,intervalPrimes,sum_filter]
  exact sum_Ico_eq_sub _ hz

private theorem endpoint_discrepancy {y z q : ℕ} (hy : 0 < y) (hz : y ≤ z) (hq : 0 < q) :
    primeDiscrepancy y z q
      (maxProgressionDiscrepancy (z-1) q + maxProgressionDiscrepancy (y-1) q) := by
  intro a ha
  have ht : ((intervalPrimes y z).card : ℝ) =
      (primeCountTotal (z-1) : ℝ) - primeCountTotal (y-1) := by
    simpa [primeCountTotal,Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
      using interval_sum y z hy hz (fun _ ↦ 1)
  have he : (#{i ∈ intervalPrimes y z | i ≡ a [MOD q]} : ℝ) =
      (primeCountUpTo (z-1) q a : ℝ) - primeCountUpTo (y-1) q a := by
    rw [← sum_boole,interval_sum y z hy hz,sum_boole,sum_boole,filter_filter,filter_filter]
    rfl
  rw [he,ht,sub_div,sub_sub_sub_comm]
  exact (abs_sub _ _).trans
    (add_le_add (residue_bound _ _ _ hq ha) (residue_bound _ _ _ hq ha))

private noncomputable def prefixError (n x : ℕ) : ℝ :=
  ∑ q ∈ testModuli (modulusCutoff (1/3) n) 1, maxProgressionDiscrepancy x q

private theorem interval_error (n : ℕ) :
    primeMeanError (modulusCutoff (1/3) n) 1 (oddPrime n) (oddPrime (2*n))
      (prefixError n (oddPrime (2*n)-1) + prefixError n (oddPrime n-1)) := by
  refine ⟨fun q ↦ maxProgressionDiscrepancy (oddPrime (2*n)-1) q +
      maxProgressionDiscrepancy (oddPrime n-1) q,
    fun _ ↦ add_nonneg (disc_nonneg _ _) (disc_nonneg _ _), ?_,?_⟩
  · intro q hq
    exact endpoint_discrepancy (oddPrime_pos _) (oddPrime_strictMono.monotone (by omega))
      (mem_Icc.mp (mem_filter.mp hq).1).1
  · rw [sum_add_distrib]
    exact le_rfl

private theorem prefix_limit {x : ℕ → ℕ}
    (hx : ∀ᶠ n : ℕ in atTop, n ≤ x n ∧ (x n : ℝ) ≤ 6*n*log n) (A : ℕ) :
    Tendsto (fun n : ℕ ↦ (log n)^A * prefixError n (x n) / n) atTop (𝓝 0) := by
  obtain ⟨C,hC,N,_,h⟩ := unconditional_bombieriVinogradov (1/3) (by norm_num) (by norm_num)
    ((A+2:ℕ):ℝ) (by positivity)
  have ht := (tendsto_const_nhds (x := 6*C)).div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
    have hp : 0 ≤ prefixError n (x n) := sum_nonneg fun q _ ↦ disc_nonneg _ _
    positivity
  filter_upwards [hx,eventually_ge_atTop N,eventually_gt_atTop 1] with n hn hn' hn''
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn'')
  have hlog := log_le_log (by positivity : 0 < (n:ℝ)) (Nat.cast_le.mpr hn.1)
  have hle : modulusCutoff (1/3) n ≤ modulusCutoff (1/3) (x n) :=
    Nat.floor_mono (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hn.1) (by norm_num))
  have hsum := h (x n) (hn'.trans hn.1)
  rw [Real.rpow_eq_pow,Real.rpow_natCast] at hsum
  have he : prefixError n (x n) ≤ C * (6*n*log n) / (log n)^(A+2) := by
    have hsub : testModuli (modulusCutoff (1/3) n) 1 ⊆ Icc 1 (modulusCutoff (1/3) (x n)) :=
      (filter_subset _ _).trans (Icc_subset_Icc_right hle)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ disc_nonneg (x n) q)).trans
      (hsum.trans ?_)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn.2 hC)
      (by positivity) (pow_le_pow_left₀ hl.le hlog _)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
    (Nat.cast_nonneg n)).trans_eq ?_
  simp only [Function.comp_apply,pow_add]
  have hnpos : 0 < (n:ℝ) := by positivity
  field_simp

theorem progressions_of_height
    (hp : ∀ᶠ n : ℕ in atTop, (oddPrime (2*n):ℝ) ≤ 6*n*log n) : lagProgressions := by
  refine ⟨fun n ↦ prefixError n (oddPrime (2*n)-1) + prefixError n (oddPrime n-1),
    Eventually.of_forall interval_error,fun A ↦ ?_⟩
  have he (m : ℕ → ℕ) (hm : ∀ n, n ≤ m n ∧ m n ≤ 2*n) :=
    prefix_limit (x := fun n ↦ oddPrime (m n)-1) (by
      filter_upwards [hp] with n hn
      have h := Nat.add_two_le_nth_prime (m n+1)
      have hl := (hm n).1
      refine ⟨by unfold oddPrime; omega,?_⟩
      exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans
        (oddPrime_strictMono.monotone (hm n).2))).trans hn) A
  simpa only [mul_add,add_div,add_zero,id_eq] using
    (he (fun n ↦ 2*n) (by intro n; omega)).add (he id (by intro n; simp; omega))

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.progressions_of_height
