/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasBinaryGap
import research.CrossBaseBiasComparison
import research.CrossBaseBiasLongRuns

/-! # Least precision tracks the end of the first unused digit's run -/

open Filter Real Topology

namespace RokickiConstant.CrossBase

private theorem runEnd_bounds_above {b : ℕ} (hb : 3 ≤ b) (K : ℕ) : ∃ S ≥ K,
    (∀ᶠ N : ℕ in atTop, biasIsolates b S N ((1/2:ℝ)^(biasBitCost b S N)) ∧
      primeRunEnd N ≤ biasBitCost b S N + 3 ∧ biasBitCost b S N ≤ primeRunEnd N + 2) ∧
    (∃ᶠ N : ℕ in atTop, biasBitCost b S N ≤ N+3) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_bias_gap_comparable hb)
  let S := max K T
  have hS m (hm : S ≤ m) := hT m ((le_max_right _ _).trans hm)
  have hu (N : ℕ) : biasIsolates b S N ((1/2:ℝ)^(primeRunEnd N+2)) := by
    intro d hd hp hD j hj
    by_contra hne
    have hex : ∃ k, d k ≠ rokickiDigit k := ⟨j,hne⟩
    let m := Nat.find hex
    have hm : d m ≠ rokickiDigit m := Nat.find_spec hex
    have hmj : m ≤ j := Nat.find_min' hex hne
    have hSm : S ≤ m := le_of_not_gt fun h ↦ hm (hp m h)
    have hprev (k) (hk:k<m) : d k = rokickiDigit k := not_not.mp (Nat.find_min hex hk)
    have h := (binary_gap_ge_runEnd (hmj.trans_lt hj) hd hprev hm).trans
      ((hS m hSm d hd hprev hm).1.trans hD)
    exact (not_le_of_gt (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0:ℝ)<1/2)
      (by norm_num) (by omega : primeRunEnd N+1 < primeRunEnd N+2))) h
  have hcost (N : ℕ) : biasIsolates b S N ((1/2:ℝ)^(biasBitCost b S N)) ∧
      biasBitCost b S N ≤ primeRunEnd N+2 := by
    have hmem : primeRunEnd N+2 ∈ {p : ℕ | biasIsolates b S N ((1/2:ℝ)^p)} := hu N
    exact ⟨Nat.sInf_mem ⟨_,hmem⟩,Nat.sInf_le hmem⟩
  refine ⟨S, le_max_left _ _, ?_, frequently_runEnd_eq_succ.mono fun N he ↦ ?_⟩
  · filter_upwards [eventually_run_predecessor S] with N hN
    obtain ⟨m,hSm,hmN,hm,hfull⟩ := hN
    obtain ⟨d,hd,hp,hne,hgap⟩ := exists_binary_boundary_candidate
      (hmN.trans (lt_primeRunEnd N)) (fun j hj hk ↦ (hfull j hj hk) ▸ hm.symm)
    have hD := (hS m hSm d hd hp hne).2.trans (mul_le_mul_of_nonneg_left hgap (by norm_num : (0:ℝ) ≤ 6))
    obtain ⟨had,hpN⟩ := hcost N
    refine ⟨had,?_,hpN⟩
    by_contra! hlt
    have hsep : 6*(1/2:ℝ)^primeRunEnd N ≤ (1/2:ℝ)^(biasBitCost b S N) := by
      have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hlt.le
      rw [pow_add] at h
      norm_num at h
      linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (primeRunEnd N)]
    exact hne (had d hd (fun j hj ↦ hp j (hj.trans_le hSm)) (hD.trans hsep) m hmN)
  · simpa [he,Nat.add_assoc] using (hcost N).2

/-- For each integer radix above two, the least precision cost differs by a bounded
amount from the first change following the first unused digit. -/
theorem biasRunEndLaw_proof : biasRunEndLaw := by
  intro b hb
  obtain ⟨S,_,h⟩ := runEnd_bounds_above hb 0
  exact ⟨S,h⟩

/-- A single seed has all four properties once the long prime runs are supplied. -/
theorem biasRunEndAndExcessLaw_of_failure (hf : biasAdditivePrecisionFails) : biasRunEndAndExcessLaw := by
  intro b hb
  obtain ⟨K,hK,hlim⟩ := biasBitCostLimit_proof b hb
  obtain ⟨S,hKS,hS,hsmall⟩ := runEnd_bounds_above hb K
  refine ⟨S,?_,hS.mono fun _ h ↦ h.2,hsmall,fun C ↦ ?_⟩
  · have hlow : Tendsto (fun N : ℕ ↦ ((N:ℝ)-2)/N) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
      simpa only [sub_zero] using h.congr' (by
        filter_upwards [eventually_gt_atTop 0] with N hN
        simp [sub_div,show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne'])
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hlim
    · filter_upwards [hS] with N hN
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := (lt_primeRunEnd N).trans_le hN.2.1
      exact_mod_cast (show (N:ℤ)-2 ≤ (biasBitCost b S N : ℤ) by omega)
    · filter_upwards [hK] with N hN
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      apply Nat.sInf_le (s := {p : ℕ | biasIsolates b S N ((1/2:ℝ)^p)})
      exact fun d hd hp hD ↦ hN d hd (fun j hj ↦ hp j (hj.trans_le hKS)) hD
  · apply ((hf b hb S C).and_eventually hS).mono
    rintro N ⟨hn,h⟩
    by_contra! hle
    apply hn
    exact fun d hd hp hD ↦ h.1 d hd hp (hD.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle))

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.biasRunEndLaw_proof
