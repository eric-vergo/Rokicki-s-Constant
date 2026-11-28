/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasPrimeDecoding
import research.CrossBaseBiasFlip
import research.CrossBaseBias

/-! # The sharp first-order precision cost of a single cross-base bias -/

open Filter Real Topology

namespace RokickiConstant.CrossBase

/-- One seed works for all precisions, including at radix three. The opposite estimate
holds for every seed by changing only the last requested bit. -/
theorem biasOptimalPrecisionLaw_proof : biasOptimalPrecisionLaw := by
  intro b hb
  refine ⟨?_, fun _ _ h ↦ not_biasIsolates_four_mul hb h⟩
  obtain ⟨S,hS⟩ := biasPrecision_from_three hb (by norm_num : (0 : ℝ) < 1)
  refine ⟨S, fun ε hε ↦ ?_⟩
  obtain ⟨T,hT⟩ := biasPrecision_from_three hb hε
  filter_upwards [eventually_ge_atTop (2*max S T)] with N hN
  intro d hd hp hclose
  have H : max S T ≤ N := by omega
  have hprev := hS (max S T) (le_max_left _ _) d hd hp (hclose.trans ?_)
  · exact hT N (by omega) d hd (fun j hj ↦ hprev j (hj.trans_le (le_max_right _ _))) hclose
  apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
  have hh : (2 : ℝ) * (max S T : ℕ) ≤ N := by exact_mod_cast hN
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) N)]

private theorem biasIsolates_mono {b S N : ℕ} {r r' : ℝ}
    (h : biasIsolates b S N r) (hle : r' ≤ r) : biasIsolates b S N r' :=
  fun d hd hp hD ↦ h d hd hp (hD.trans hle)

/-- The least sufficient integer precision, divided by the number of recovered bits,
converges to one for a single finite seed at each integer radix at least three. -/
theorem biasBitCostLimit_proof : biasBitCostLimit := by
  intro b hb
  obtain ⟨⟨S,hS⟩, hlo⟩ := biasOptimalPrecisionLaw_proof b hb
  have hupper (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
      biasIsolates b S N ((1/2 : ℝ)^(biasBitCost b S N)) ∧
      biasBitCost b S N ≤ ⌈(1+ε)*(N:ℝ)⌉₊ := by
    filter_upwards [hS ε hε] with N hN
    let p := ⌈(1+ε)*(N:ℝ)⌉₊
    have hp : biasIsolates b S N ((1/2 : ℝ)^p) := biasIsolates_mono hN (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (Nat.le_ceil _))
    have hmem : p ∈ {t : ℕ | biasIsolates b S N ((1/2 : ℝ)^t)} := hp
    exact ⟨Nat.sInf_mem ⟨p,hmem⟩, Nat.sInf_le hmem⟩
  refine ⟨S, (hupper 1 (by norm_num)).mono fun _ h ↦ h.1, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hupper (ε/2) (by positivity), eventually_gt_atTop S,
    eventually_gt_atTop ⌈4/ε⌉₊] with N hN hSN hlarge
  let p := biasBitCost b S N
  have hnp : N < p+2 := by
    by_contra! hle
    apply hlo S N hSN
    apply biasIsolates_mono hN.1
    have hl := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hle
    rw [pow_add] at hl
    norm_num at hl
    linarith
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbig : 4/ε < (N:ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hlarge)
  have heN := (div_lt_iff₀ hε).mp hbig
  have hpl : (N:ℝ) < p+2 := by exact_mod_cast hnp
  have hpu : (p:ℝ) < (1+ε/2)*N+1 :=
    (by exact_mod_cast hN.2 : (p:ℝ) ≤ ⌈(1+ε/2)*(N:ℝ)⌉₊).trans_lt (Nat.ceil_lt_add_one (by positivity))
  change dist ((p:ℝ)/N) 1 < ε
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h := (lt_div_iff₀ hN₀).mpr (show (1-ε)*(N:ℝ) < p by nlinarith)
    linarith
  · have h := (div_lt_iff₀ hN₀).mpr (show (p:ℝ) < (1+ε)*N by nlinarith)
    linarith

/-- With seed 10, the measured rational interval `[12/25,49/100]` already forces
the next bit to be one. This is a finite certificate at N=3. -/
theorem quartic_seed_ten_forces_third :
    distinctFailureBias 4 ∈ Set.Icc (12/25 : ℝ) (49/100) ∧
      ∀ d : ℕ → ℕ, (∀ j, d j ≤ 1) → d 0 = 1 → d 1 = 0 →
        streamBias 4 d ∈ Set.Icc (12/25 : ℝ) (49/100) → d 2 = 1 := by
  constructor
  · have h := distinctFailureQuarticInterval_proof
    exact ⟨(by norm_num : (12/25 : ℝ) ≤ 68053505983247/140737488355328).trans h.1,
      h.2.trans (by norm_num)⟩
  intro d hd h₀ h₁ hI
  by_contra! hn
  have h₂ : d 2 = 0 := by have := hd 2; omega
  have hb₀ := binaryTail_succ hd 0
  have hb₁ := binaryTail_succ hd 1
  have hb₂ := binaryTail_succ hd 2
  have hs₀ := expansionTail_succ (by decide : 2 ≤ 4) (fun j ↦ (hd j).trans_lt (by decide : 1 < 4)) 0
  have hy := (expansionTail_mem_Icc (by decide : 2 ≤ 4)
    (fun j ↦ (hd j).trans_lt (by decide : 1 < 4)) 1).1
  have hx := (binaryTail_mem_Icc hd 3).2
  norm_num [h₀,h₁,h₂] at hb₀ hb₁ hb₂ hs₀
  have hmin := hI.1
  norm_num [streamBias] at hmin
  linarith

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.biasBitCostLimit_proof
#print axioms RokickiConstant.CrossBase.quartic_seed_ten_forces_third
