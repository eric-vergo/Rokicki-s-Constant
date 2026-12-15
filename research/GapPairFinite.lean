/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairExtendedTargets
import research.GapShortAtoms
import research.GapSampleCost

/-! # Finite entropy bound on every large subset of starts -/

open Finset Real
namespace RokickiConstant.GapCarry

theorem sampleCost_mono {α : Type} [DecidableEq α] (Y : ℕ → α) {J I : Finset ℕ}
    (hs : J ⊆ I) : sampleCost J Y ≤ sampleCost I Y := by
  rw [sampleCost_eq I]
  refine (sampleCost_cross _ Y (observedMass I Y) (fun _ _ _ _ he ↦ he)
    (fun _ ht ↦ observedMass_pos (image_mono Y hs ht)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun _ hi _ ↦ antiLog_nonneg hi))
  exact (sum_le_sum_of_subset_of_nonneg (image_mono Y hs)
    (fun _ _ _ ↦ observedMass_nonneg ..)).trans (observedMass_sum ..)

theorem pair_cost_nonneg (I : Finset ℕ) (k : ℕ) : 0 ≤ sampleCost I (pairWord k) := by
  rw [sampleCost_eq]
  exact sum_nonneg fun _ hi ↦ antiLog_nonneg hi

private theorem retain_loss {m n L x : ℝ} (hm : 0 ≤ m) (hn : n ≤ m)
    (hl : 200 ≤ L) (hx : x ≤ L) (h : m-n ≤ 24*m/L^2) :
    m ≤ 2*n ∧ m*(x-38*log L) ≤ n*(x-37*log L) := by
  have hp : 0 < L := by linarith
  have hL : 1/2 ≤ log L := by
    linarith only [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
      log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ L by linarith)]
  have hv : (m-n)*L ≤ m/2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [(le_div_iff₀ (sq_pos_of_pos hp)).mp h,
      mul_le_mul_of_nonneg_left hl hm,hm]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hn)]
  · linarith only [hv,mul_le_mul_of_nonneg_left
      (show x-37*log L ≤ L by linarith) (sub_nonneg.mpr hn),mul_le_mul_of_nonneg_left hL hm]

theorem pairFiniteLaw_proof : pairFiniteLaw := by
  intro N hn hx hp L he k hk hu I hi hs
  have hm := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hl := hx.trans he
  have hl' : 0 < L := by linarith
  by_cases h : log (log N) ≤ 38*log L
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))).trans
        (pair_cost_nonneg ..)
  have hr : L^4 ≤ log N := by
    apply (log_le_log_iff (by positivity) hm).mp
    rw [log_pow]
    norm_num
    linarith
  let J := I.filter fun i ↦ (primeOffset i (2*k):ℝ) ≤ L^4*log N
  have hj : J ⊆ I := filter_subset ..
  have hv : (I.card:ℝ)-J.card ≤ 24*I.card/L^2 := span_loss hn hp hl hr hu I hi hs
  obtain ⟨hc,ht⟩ := retain_loss (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hj)) hl he hv
  have hN : (N:ℝ) ≤ 4*J.card := by
    linarith only [hc,show (N:ℝ) ≤ 2*I.card by exact_mod_cast hs]
  let Y := pairWord k
  have hd (i) (hi' : i ∈ J) :
      (k:ℝ)*(log (log N) - 37*log L) ≤
        log ((J.card:ℝ)/(J.filter fun j ↦ Y j = Y i).card) := by
    let F := J.filter fun j ↦ Y j = Y i
    have hf : 0 < (F.card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi',rfl⟩⟩)
    have hF : F ⊆ J := filter_subset ..
    have ha := short_atom hn hp hl he hr hk hu (hF.trans (hj.trans hi))
      (fun j hj ↦ (mem_filter.mp (hF hj)).2) (Y i) (fun _ h ↦ (mem_filter.mp h).2)
    have hb : log N ^ k / (4*L^(36*k)) ≤ (J.card:ℝ)/F.card := by
      rw [div_le_div_iff₀ (by positivity) hf,mul_comm _ (F.card:ℝ)]
      exact ha.trans ((mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq (by ring))
    refine le_trans ?_ (log_le_log (by positivity) hb)
    rw [log_div (by positivity) (by positivity),log_pow,log_mul (by norm_num) (by positivity),
      log_pow,Nat.cast_mul]
    have hw : log 4 ≤ log L := log_le_log (by norm_num) (by linarith)
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    norm_num
    linarith only [hw, mul_le_mul_of_nonneg_right hk' (log_nonneg (show 1 ≤ L by linarith))]
  have hw := sum_le_sum hd
  rw [sum_const,nsmul_eq_mul] at hw
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    (hw.trans (sampleCost_mono Y hj))

end RokickiConstant.GapCarry
