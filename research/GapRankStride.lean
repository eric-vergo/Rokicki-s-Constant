/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankStrideTargets
import research.GapRankWheelScale
import research.GapRankWord

/-! # From sparsely captured stride-two words to a lower bound on rank -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem strides_support {k A t : ℕ} (hk : 0 < k) {c x : ℝ} (hc : 0 < c)
    (ht : (t:ℝ) ≤ (2*c/exp 1)^k) (ha : (A:ℝ) ≤ k*(x/2-1)) :
    (t:ℝ)*((A+k).choose k : ℝ) ≤ (c*x)^k := by
  refine (mul_le_mul ht (choose_power _ _) (by positivity) (by positivity)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [Nat.cast_add]
  have hp : (A:ℝ)+k ≤ k*(x/2) := by linarith
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ exp 1/k)) (by positivity : 0 ≤ 2*c/exp 1)).trans_eq
      (by field_simp)

private theorem strides_cost {N h A m : ℕ} (hn : 1 < N) {δ : ℝ}
    (hd : 2*(h:ℝ) ≤ δ*N) (hm : (m:ℝ) ≤ δ*N)
    (ha : ((h:ℝ)+1)*(log N/2-1) ≤ (A:ℝ)+1)
    (hc : (N-2*h-m)*(A+1) ≤ (h+1)*shortRankSum N) :
    (1/2-δ)*(N*log N)-N ≤ shortRankSum N := by
  let b := N-2*h-m
  have hb : (N:ℝ)-2*δ*N ≤ b := by
    have ht : N ≤ b+2*h+m := by unfold b; omega
    have hv : (N:ℝ) ≤ b+2*(h:ℝ)+m := by exact_mod_cast ht
    linarith
  have hb' : (b:ℝ) ≤ N := Nat.cast_le.mpr (by unfold b; omega)
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hu : (b:ℝ)*((A:ℝ)+1) ≤ ((h:ℝ)+1)*shortRankSum N := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)+1 by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg b)).trans hu)
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ ((h:ℝ)+1)*log N by positivity),
    mul_le_mul_of_nonneg_right hb' (show 0 ≤ (h:ℝ)+1 by positivity)]

theorem strideCriterion_proof : strideCriterion := by
  rintro ⟨c,hc,_,hb⟩
  have hc' : 0 < c := (by positivity : 0 < exp 1/2).trans hc
  apply shortRankCriterion_proof
  intro ε he
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ((hb (ε/2) (by positivity)).and_eventually ((eventually_gt_atTop 1).and
    ((hl.eventually_ge_atTop 2).and (hl.eventually_ge_atTop (2/ε))))).mono ?_
  rintro N ⟨⟨h,hn,hd,ht,hw⟩,hn',hx,he'⟩ f hf
  change 2 ≤ log N at hx
  let A := ⌊((h:ℝ)+1)*(log N/2-1)⌋₊
  have ha : (A:ℝ) ≤ ((h:ℝ)+1)*(log N/2-1) :=
    Nat.floor_le (mul_nonneg (by positivity) (by linarith))
  obtain ⟨I,hi,hh,hcost,hs⟩ := rankWordLaw_proof N 2 h A hn
  have hm : (I.card:ℝ) ≤ ε/2*N := by
    refine hw I hi hh ((Nat.cast_le.mpr hs).trans ?_)
    rw [add_assoc A h 1,Nat.cast_mul]
    exact strides_support (Nat.succ_pos _) hc' ht (by simpa using ha)
  refine le_trans ?_ ((strides_cost hn' hd hm (Nat.lt_floor_add_one _).le hcost).trans
    (shortRankSum_le hf))
  have ht := (div_le_iff₀ he).mp (show 2/ε ≤ log N from he')
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) N)]

end RokickiConstant.GapCarry
