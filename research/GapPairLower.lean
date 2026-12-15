/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairRateTargets
import research.GapPredictive
import research.GapShannonMoment
import research.GapTrimCriterion
import research.GapWordInformation

/-! # The leading entropy lower bound for exact innovations -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem initial_decode {L k i j : ℕ} (hi : L ≤ i) (hj : L ≤ j)
    (he : pastLabel L i = pastLabel L j) (hp : pairWord k i = pairWord k j) :
    signatureWord L 2 k i = signatureWord L 2 k j := by
  have ht (u : ℕ) (hu : u ≤ k) : pastLabel L (i+2*u) = pastLabel L (j+2*u) := by
    induction u with
    | zero => exact he
    | succ u ih =>
      have hv : blockNumerator (i+2*u) 2 = blockNumerator (j+2*u) 2 := congrFun hp ⟨u,hu⟩
      rw [Nat.mul_succ,← add_assoc,← add_assoc]
      exact (label_extension (by omega) (by omega) (ih (by omega))).mpr
        (by rw [hv])
  exact funext fun u ↦ ht _ (Nat.le_of_lt_succ u.isLt)

theorem pair_projection_cost {N L k : ℕ} (hl : L ≤ N) {I : Finset ℕ}
    (hi : I ⊆ Ico N (2*N-2*k)) :
    sampleCost I (signatureWord L 2 k) ≤
      N * log ((2:ℝ)^L) + sampleCost (Ico N (2*N-2*k)) (pairWord k) := by
  let J := Ico N (2*N-2*k)
  let Y := pairWord k
  let Z i := (pastLabel L i,Y i)
  let p := observedMass J Y
  let q (z : ℕ × (Fin k → ℕ)) := p z.2 / (2:ℝ)^L
  have hh (i) (h : i ∈ I) : 0 < p (Y i) := observedMass_pos (mem_image_of_mem Y (hi h))
  have hs : I.image Z ⊆ range (2^L) ×ˢ J.image Y := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),mem_image_of_mem Y (hi h)⟩
  have hp (x) (h : x ∈ I.image Z) : 0 < q x := by
    obtain ⟨i,he,rfl⟩ := mem_image.mp h
    exact div_pos (hh i he) (by positivity)
  have hq : ∑ x ∈ I.image Z, q x ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦
      div_nonneg (observedMass_nonneg ..) (by positivity))).trans ?_
    rw [← sum_div,sum_product]
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^L ≠ 0)]
    exact observedMass_sum _ _
  have hd (i) (hu : i ∈ I) (j) (hv : j ∈ I) (h : Z i = Z j) :=
    initial_decode (hl.trans (mem_Ico.mp (hi hu)).1) (hl.trans (mem_Ico.mp (hi hv)).1)
      (congrArg Prod.fst h) (k := k) (congrArg Prod.snd h)
  have he (i) (h : i ∈ I) : -log (q (Z i)) = log ((2:ℝ)^L) + -log (p (Y i)) := by
    change -log (p (Y i)/(2:ℝ)^L) = _
    rw [log_div (hh i h).ne' (by positivity)]
    ring
  refine (sampleCost_cross _ Z q hd hp hq).trans ?_
  rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,sampleCost_eq]
  have hm : (I.card:ℝ) ≤ N := Nat.cast_le.mpr
    ((card_le_card hi).trans (by rw [Nat.card_Ico]; omega))
  exact add_le_add (mul_le_mul_of_nonneg_right hm
    (log_nonneg (one_le_pow₀ (by norm_num)))) (sum_le_sum_of_subset_of_nonneg hi
      (fun _ hi _ ↦ antiLog_nonneg hi))

private theorem depth_cost {N : ℕ} (hn : 1 < N) :
    log ((2:ℝ)^rankDepth N) ≤ log (4/log 2) + log (log N) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hx := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  rw [← log_mul (by positivity) hx.ne']
  apply log_le_log (by positivity)
  let k := Nat.log 2 N
  have hk : 0 < k := Nat.log_pos_iff.mpr ⟨hn,by decide⟩
  have ha : (2:ℝ)^Nat.log 2 k ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 hk.ne'
  have hb : (2:ℝ)^k ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hc := log_le_log (by positivity) hb
  rw [log_pow] at hc
  change (2:ℝ)^(Nat.log 2 k+1+1) ≤ _
  rw [pow_succ,pow_succ,div_mul_eq_mul_div,le_div_iff₀ h₂]
  linarith only [hc,mul_le_mul_of_nonneg_right ha h₂.le]

theorem pair_word_lower {k : ℕ} {b : ℝ} (hb : b < k) (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, b * (N*log (log N)) <
      sampleCost (Ico N (2*N-2*k)) (pairWord k) := by
  let s := (max b 0 + k)/2+1
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hs : s < (k:ℝ)+1 := by unfold s; linarith [max_lt_iff.mpr ⟨hb,hk'⟩]
  have hs' : 1 < s := by unfold s; linarith [le_max_right b (0:ℝ)]
  have hb' : b+1 < s := by unfold s; linarith [le_max_left b (0:ℝ)]
  let ε := min (1/2) ((s-(b+1))/(2*s))
  have he : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have he' : ε ≤ 1/2 := min_le_left _ _
  have hv : 0 < (1-ε)*s-1-b := by
    have ht := (le_div_iff₀ (by linarith : 0 < 2*s)).mp
      (show ε ≤ (s-(b+1))/(2*s) from min_le_right _ _)
    linarith
  have h₁ := (loglog_atTop.const_mul_atTop hv).eventually_gt_atTop
    ((1-ε)*log 4 + log (4/log 2))
  have h₂ := (loglog_atTop.const_mul_atTop (by linarith : 0 < s)).eventually_ge_atTop (log 4)
  filter_upwards [rawTrimLaw_proof 2 k (by decide) s hs ε he,rankDepth_bound,
      eventually_gt_atTop 1,h₁,h₂] with N hN hl hn h₃ h₄
  obtain ⟨I,hi,hc,hm⟩ := hN
  have hx := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  have hu : 0 < (N:ℝ) := by positivity
  have hh : 0 < (I.card:ℝ) := by nlinarith
  have ht : (log N)^s/4 * rawSquares (rankDepth N) 2 k I ≤ (I.card:ℝ)^2 := by
    rw [div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)/2)
      (by nlinarith : (N:ℝ)/2 ≤ I.card) 2]
  have hw := (sampleCost_lower_of_moment _ (card_pos.mp (Nat.cast_pos.mp hh))
    (by positivity) ht).trans (pair_projection_cost (show rankDepth N ≤ N by omega) hi)
  rw [log_div (by positivity) (by norm_num),log_rpow hx] at hw
  change (1-ε)*log 4 + log (4/log 2) < ((1-ε)*s-1-b)*log (log N) at h₃
  change log 4 ≤ s*log (log N) at h₄
  linarith only [hw,mul_le_mul_of_nonneg_right
    (show (1-ε)*N ≤ I.card by linarith only [hc]) (sub_nonneg.mpr h₄),
    mul_le_mul_of_nonneg_left (depth_cost hn) hu.le,mul_lt_mul_of_pos_left h₃ hu]

end RokickiConstant.GapCarry
