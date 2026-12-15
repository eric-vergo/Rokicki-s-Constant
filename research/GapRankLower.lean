/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankPacking
import research.GapRankScale

/-! # Every fixed exponent below one for the actual prime signature ranks -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem tuple_slack {s : ℝ} (hs : s < 1) :
    ∃ h : ℕ, ∀ A : ℝ, ∀ᶠ N : ℕ in atTop,
      A * log N * ((log N)^s)^(h+1) < log N^h := by
  obtain ⟨h,hh⟩ := exists_nat_gt ((1+s)/(1-s))
  let a := (h:ℝ) - 1 - s*((h+1:ℕ):ℝ)
  have ha : 0 < a := by
    unfold a
    push_cast
    linarith only [(div_lt_iff₀ (sub_pos.mpr hs)).mp hh]
  refine ⟨h,fun A ↦ ?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [((tendsto_rpow_atTop ha).comp hl).eventually_gt_atTop A,
    eventually_gt_atTop 1] with N hv hn
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  change A < (log N)^a at hv
  unfold a at hv
  rw [rpow_sub hx,rpow_mul_natCast hx.le,rpow_sub hx,rpow_one,rpow_natCast,
    lt_div_iff₀ (by positivity),lt_div_iff₀ hx] at hv
  exact (by simpa only [mul_right_comm A] using hv)

private theorem rank_power_lower {s : ℝ} (hs : s < 1) (hs' : 0 ≤ s) :
    ∀ᶠ N : ℕ in atTop, ∀ f, shortCode N f →
      N * (log N)^s ≤ ∑ i ∈ Ico N (2*N), (f i : ℝ) := by
  obtain ⟨h,hu⟩ := tuple_slack hs
  obtain ⟨K,R,hK,hR,hw⟩ := cheap_words h
  obtain ⟨C,hC,hv⟩ := controlled_tuple_count h
  obtain ⟨k,hk⟩ := exists_nat_gt K
  let d := 8*((h:ℝ)+1)
  let A := 2*(1/log 2)*((d+1)^(h+1)*(k:ℝ)^h)*(C*R^((h+1)^2))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hw,hv,rankPeriod_bound,rankDepth_bound,hu A,hl.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with N hw' hv' ht hd ha hx hn f hf
  change 1 ≤ log N at hx
  have hx' := zero_lt_one.trans_le hx
  have hr := zero_lt_one.trans_le hR
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  have hy := one_le_rpow hx hs'
  let M := ⌊d*(log N)^s⌋₊+1
  have hm : d*(log N)^s ≤ M := by
    unfold M
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hm' : (M:ℝ) ≤ (d+1)*(log N)^s := by
    unfold M d
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 8*((h:ℝ)+1)*(log N)^s)]
  by_contra! hsmall
  have hh : 8*((h:ℝ)+1)*(∑ i ∈ Ico N (2*N), (f i:ℝ)) ≤ N*M := by
    unfold d at hm
    exact (mul_le_mul_of_nonneg_left hsmall.le (by positivity)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hm (by positivity))
  obtain ⟨I,hi,hsize,hi',hb,hc,hm''⟩ := hw' M (Nat.succ_pos _) f hh
  have he (i) (hx : i ∈ I) : primeOffset i h < k*2^rankDepth N := by
    have hz := (Nat.cast_le.mpr (hb i hx)).trans (Nat.floor_le (mul_pos hK hx').le)
    exact_mod_cast hz.trans_lt (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hk
      (log_le_rankModulus hn) hx' (Nat.cast_nonneg k))
  have htup : ((I.image (packetTuple h)).card:ℝ) ≤
      (rankPeriod N:ℝ) * ((M:ℝ)^(h+1)*(k:ℝ)^h) := by
    exact_mod_cast rank_tuple_count hf (rankPeriod_pos N) (by omega) hi hi' he hm''
  have hu' := htup.trans (mul_le_mul ht (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hm' _) (by positivity)) (by positivity) (by positivity))
  have hsieve := hv' _ _ hR I hi hb hc
  have hbad : (N:ℝ)/2 * log N^h ≤ N/2 * (A * log N * ((log N)^s)^(h+1)) := by
    refine ((mul_le_mul_of_nonneg_right hsize (by positivity)).trans hsieve).trans
      ((mul_le_mul_of_nonneg_right hu' (by positivity)).trans_eq ?_)
    unfold A
    rw [mul_pow]
    ring
  exact (not_lt_of_ge hbad) (mul_lt_mul_of_pos_left ha (by positivity))

theorem shortRankLower_proof : shortRankLower := by
  intro s hs
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [rank_power_lower (max_lt_iff.mpr ⟨hs,zero_lt_one⟩) (le_max_right _ _),
    hl.eventually_ge_atTop 1] with N hv hx f hf
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (show 1 ≤ log N from hx) (le_max_left s 0)) (Nat.cast_nonneg N)).trans (hv f hf)

end RokickiConstant.GapCarry
