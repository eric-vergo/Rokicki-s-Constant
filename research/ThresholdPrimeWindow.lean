/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThresholdWindowTargets
import RokickiConstantPNT.CoordinateSize
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Prime counts in backward windows of length comparable to the strict prime count -/

open Filter Finset Real Asymptotics
open scoped Topology
namespace RokickiConstant.ErdosResidueTargets

private theorem weighted_window_bounds {u t : ℕ} (hu : 0 < u) (hut : u ≤ t) :
    ((Nat.count Nat.Prime t : ℝ) - Nat.count Nat.Prime u) * log u ≤
      Chebyshev.theta (t-1 : ℕ) - Chebyshev.theta (u-1 : ℕ) ∧
    Chebyshev.theta (t-1 : ℕ) - Chebyshev.theta (u-1 : ℕ) ≤
      ((Nat.count Nat.Prime t : ℝ) - Nat.count Nat.Prime u) * log t := by
  have ht : 0 < t := hu.trans_le hut
  have hsubset := Nat.primesBelow_mono hut
  let S := t.primesBelow \ u.primesBelow
  have hθ : Chebyshev.theta (t-1 : ℕ) - Chebyshev.theta (u-1 : ℕ) =
      ∑ q ∈ S, log (q : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    simp only [Nat.primesLE, Nat.sub_add_cancel (Nat.one_le_of_lt ht),
      Nat.sub_add_cancel (Nat.one_le_of_lt hu)]
    exact (eq_sub_of_add_eq (sum_sdiff hsubset)).symm
  have hc : (S.card : ℝ) = (Nat.count Nat.Prime t : ℝ) - Nat.count Nat.Prime u := by
    rw [show S.card = t.primesBelow.card - u.primesBelow.card from card_sdiff_of_subset hsubset,
      Nat.cast_sub (card_le_card hsubset), Nat.primesBelow_card_eq_primeCounting',
      Nat.primesBelow_card_eq_primeCounting']
    rfl
  rw [hθ,← hc]
  constructor
  · rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro q hq
    have hqu : u ≤ q := by
      have h := mem_sdiff.mp hq
      by_contra! hlt
      exact h.2 (Nat.mem_primesBelow.mpr ⟨hlt,(Nat.mem_primesBelow.mp h.1).2⟩)
    exact log_le_log (by exact_mod_cast hu) (by exact_mod_cast hqu)
  · rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro q hq
    have h := Nat.mem_primesBelow.mp (mem_sdiff.mp hq).1
    exact log_le_log (by exact_mod_cast h.2.pos) (by exact_mod_cast h.1.le)

private theorem scale_theta_error {T E : ℕ → ℕ}
    (h : thetaLogSaving) (hT : Tendsto (fun k ↦ (T k : ℝ)) atTop atTop)
    (hE : Tendsto (fun k ↦ (E k : ℝ) / T k) atTop (𝓝 1)) :
    Tendsto (fun k ↦ (Chebyshev.theta (E k) - E k) * log (T k) / T k) atTop (𝓝 0) := by
  have he := (isEquivalent_iff_tendsto_one (hT.eventually_ne_atTop 0)).2 hE
  have heT := he.symm.tendsto_atTop hT
  have heN := (tendsto_natCast_atTop_iff (R := ℝ)).1 heT
  have hlog := (isEquivalent_iff_tendsto_one
    ((tendsto_log_atTop.comp heT).eventually_ne_atTop 0)).1 ((he.log hT).symm)
  have H := ((h.comp heN).mul hE).mul hlog
  simp only [zero_mul] at H
  refine H.congr' ?_
  filter_upwards [hT.eventually_gt_atTop 1, heT.eventually_gt_atTop 1] with k ht he'
  have ht₀ : (T k : ℝ) ≠ 0 := by linarith
  have he₀ : (E k : ℝ) ≠ 0 := by linarith
  have hle := (log_pos he').ne'
  change ((Chebyshev.theta (E k) - E k) * log (E k) / E k) *
    ((E k : ℝ) / T k) * (log (T k) / log (E k)) = _
  field_simp

/-- A logarithmic saving in Chebyshev's theta error implies the strict dyadic window law. -/
theorem primeWindowLaw_of_thetaLogSaving : thetaLogSaving → primeWindowLaw := by
  intro h a ha
  let T (k : ℕ) : ℕ := 2^k
  let U := windowStart a
  let D (k : ℕ) : ℕ := ⌊a * dyadicCount k⌋₊
  let L (k : ℕ) : ℝ := log (T k)
  have hTn : Tendsto T atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hT : Tendsto (fun k ↦ (T k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hTn
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp hT
  have hL₀ : Tendsto (fun k ↦ L k / T k) atTop (𝓝 0) := by
    simpa [L, Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hT
  have hP : Tendsto (fun k ↦ (dyadicCount k : ℝ) * L k / T k) atTop (𝓝 1) := by
    refine RokickiConstant.PNT.tendsto_primeCounting_two_pow_mul_div.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hnp : ¬ (T k).Prime := Nat.Prime.not_prime_pow' (by omega)
    have heq : (T k).primeCounting = dyadicCount k := by
      change Nat.count Nat.Prime (T k+1) = Nat.count Nat.Prime (T k)
      simp [Nat.count_succ,hnp]
    rw [heq]
    simp [L,T,log_pow,mul_assoc]
  have hLn (k : ℕ) : 0 ≤ L k := log_nonneg (by
    change (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)
    push_cast
    exact one_le_pow₀ (by norm_num))
  have hr : Tendsto (fun k ↦ (a * dyadicCount k - D k) * (L k / T k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hL₀
    · exact mul_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity))) (by
        exact div_nonneg (hLn k) (by positivity))
    · apply mul_le_of_le_one_left
      · exact div_nonneg (hLn k) (by positivity)
      · exact sub_le_iff_le_add.mpr (by simpa [D,add_comm] using
          (Nat.lt_floor_add_one (a * dyadicCount k)).le)
  have hD : Tendsto (fun k ↦ (D k : ℝ) * L k / T k) atTop (𝓝 a) := by
    have H := (hP.const_mul a).sub hr
    simp only [mul_one,sub_zero] at H
    exact H.congr fun k ↦ by ring
  have hD₀ : Tendsto (fun k ↦ (D k : ℝ) / T k) atTop (𝓝 0) := by
    refine (hD.div_atTop hL).congr' ?_
    filter_upwards [hL.eventually_ne_atTop 0] with k hk
    change ((D k : ℝ) * L k / T k) / L k = _
    field_simp
  have hDT : ∀ᶠ k in atTop, D k ≤ T k := by
    filter_upwards [hD₀.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
      hT.eventually_gt_atTop 0] with k hd ht
    have hh : (D k : ℝ) ≤ T k := by simpa using ((div_lt_iff₀ ht).1 hd).le
    exact_mod_cast hh
  have hU : Tendsto (fun k ↦ (U k : ℝ) / T k) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x := (1 : ℝ))).sub hD₀
    rw [sub_zero] at H
    refine H.congr' ?_
    filter_upwards [hDT,hT.eventually_ne_atTop 0] with k hd ht
    change 1 - D k / (T k : ℝ) = ((T k - D k : ℕ) : ℝ) / T k
    rw [Nat.cast_sub hd,sub_div,div_self ht]
  have hUT : Tendsto U atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).1
      ((isEquivalent_iff_tendsto_one (hT.eventually_ne_atTop 0)).2 hU |>.symm.tendsto_atTop hT)
  have hpred {E : ℕ → ℕ} (het : Tendsto E atTop atTop)
      (he : Tendsto (fun k ↦ (E k : ℝ) / T k) atTop (𝓝 1)) :
      Tendsto (fun k ↦ ((E k - 1 : ℕ) : ℝ) / T k) atTop (𝓝 1) := by
    have H := he.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hT)
    rw [sub_zero] at H
    refine H.congr' ?_
    filter_upwards [het.eventually_ge_atTop 1] with k hk
    rw [Nat.cast_sub hk, Nat.cast_one,sub_div]
  have hTerr := scale_theta_error h hT (hpred hTn (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hT.eventually_ne_atTop 0] with k hk
    exact (div_self hk).symm))
  have hUerr := scale_theta_error h hT (hpred hUT hU)
  let W (k : ℕ) := Chebyshev.theta (T k-1 : ℕ) - Chebyshev.theta (U k-1 : ℕ)
  have hW : Tendsto (fun k ↦ W k * L k / T k) atTop (𝓝 a) := by
    have H := (hTerr.sub hUerr).add hD
    simp only [sub_self,zero_add] at H
    refine H.congr' ?_
    filter_upwards [hDT,hTn.eventually_ge_atTop 1,hUT.eventually_ge_atTop 1] with k hd ht hu
    have hsub : (U k : ℝ) = T k - D k := Nat.cast_sub hd
    simp only [W,L,Nat.cast_sub ht,Nat.cast_sub hu,Nat.cast_one,hsub]
    ring
  have hlog := (isEquivalent_iff_tendsto_one (hL.eventually_ne_atTop 0)).1
    (((isEquivalent_iff_tendsto_one (hT.eventually_ne_atTop 0)).2 hU).log hT)
  let C (k : ℕ) : ℝ := (dyadicCount k : ℝ) - Nat.count Nat.Prime (U k)
  have hB (k : ℕ) (hk : 0 < U k) :
      C k * log (U k) ≤ W k ∧ W k ≤ C k * L k :=
    weighted_window_bounds hk (Nat.sub_le _ _)
  have hlim : Tendsto (fun k ↦ C k * (L k)^2 / T k) atTop (𝓝 a) := by
    have H := hW.div hlog one_ne_zero
    rw [div_one] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hW H ?_ ?_
    · filter_upwards [hUT.eventually_gt_atTop 0] with k hk
      have hl : 0 ≤ L k := hLn k
      calc
        W k * L k / T k ≤ C k * L k * L k / T k :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hB k hk).2 hl) (by positivity)
        _ = _ := by ring
    · filter_upwards [hUT.eventually_gt_atTop 1,hL.eventually_gt_atTop 0,
        hT.eventually_gt_atTop 0] with k hk hl ht
      have hu : 0 < log (U k) := log_pos (by exact_mod_cast hk)
      change C k * L k ^ 2 / T k ≤ (W k * L k / T k) / (log (U k) / L k)
      apply (le_div_iff₀ (div_pos hu hl)).2
      calc
        C k * L k ^ 2 / T k * (log (U k) / L k) =
          (C k * log (U k)) * L k / T k := by field_simp
        _ ≤ W k * L k / T k :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hB k (by omega)).1 hl.le) ht.le
  simpa [C,U,L,T,log_pow] using hlim

end RokickiConstant.ErdosResidueTargets

#print axioms RokickiConstant.ErdosResidueTargets.primeWindowLaw_of_thetaLogSaving
