/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairFinite
import research.GapWordInformation
import research.GapPairRetained

/-! # Pair entropy through the required order and along all subpower lengths -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry
open PrimeTupleSelberg

private theorem pair_population (N k : ℕ) :
    (Ico N (2*N-2*k)).card = N-2*k := by rw [Nat.card_Ico]; omega

theorem pairExtendedLaw_proof : pairExtendedLaw := by
  filter_upwards [prime_at_triple,eventually_gt_atTop 1,
    loglog_atTop.eventually_ge_atTop 200] with N hp hn hx L he k hk hu
  have hl := hx.trans he
  have hx' := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hl' : 0 < L := by linarith
  by_cases ht : log (log N) ≤ 38*log L
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr ht)).trans
      (div_nonneg (pair_cost_nonneg ..) (Nat.cast_nonneg _))
  have hr : L^4 ≤ log N := by
    apply (log_le_log_iff (by positivity) hx').mp
    rw [log_pow]
    norm_num
    linarith
  have hm : 4*k ≤ N := by
    have hs : 4*(k:ℝ) ≤ N := by
      linarith only [hu,hr,log_le_sub_one_of_pos (show 0 < (N:ℝ) by positivity),
        mul_le_mul_of_nonneg_right (show 4 ≤ L^2 by nlinarith) (sq_nonneg L)]
    exact_mod_cast hs
  have hg := pairFiniteLaw_proof N hn hx hp L he k hk hu (Ico N (2*N-2*k))
    (Ico_subset_Ico le_rfl (Nat.sub_le ..)) (by rw [pair_population]; omega)
  rw [pair_population,mul_comm (↑(N-2*k):ℝ)] at hg
  exact (le_div_iff₀ (by exact_mod_cast (show 0 < N-2*k by omega) : 0 < (↑(N-2*k):ℝ))).mpr hg

theorem pairLongLaw_proof : pairLongLaw := by
  refine ⟨38,by norm_num,?_⟩
  filter_upwards [pairExtendedLaw_proof] with N hN
  exact hN _ le_rfl

theorem pair_half_upper :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 4*k ≤ N →
      pairEntropy N k ≤ k*(log (log N)+3) := by
  obtain ⟨η,hη,h⟩ := pairRetainedLaw_proof
  filter_upwards [h,eventually_gt_atTop 1] with N hN hn k hk
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hm : 0 < (↑(N-2*k):ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : (N:ℝ) ≤ 2*(↑(N-2*k):ℝ) := by exact_mod_cast (show N ≤ 2*(N-2*k) by omega)
  have hh := hN k (Ico N (2*N-2*k)) Subset.rfl
    (card_pos.mp (by rw [pair_population]; omega))
  rw [pair_population] at hh
  have hs : log (N*log N/(2*↑(N-2*k))) ≤ log (log N) := by
    refine log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr ?_)
    exact (mul_le_mul_of_nonneg_right hv hx.le).trans_eq (mul_comm ..)
  apply (div_le_iff₀ hm).mpr
  refine hh.trans ?_
  rw [mul_right_comm]
  gcongr
  linarith only [hs,hη,log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]

theorem pairSubpowerLaw_proof : pairSubpowerLaw := by
  intro k hk ht
  have hs : ∀ᶠ N : ℕ in atTop, 4*k N ≤ N := by
    have hd := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hk,ht.eventually_le_const zero_lt_one,
      hd.eventually_le_const (by norm_num : (0:ℝ)<1/4),loglog_atTop.eventually_gt_atTop 0,
      eventually_gt_atTop 1] with N hn hu he hx hp
    have hm := log_pos (show 1 < (N:ℝ) by exact_mod_cast hp)
    have hl := (log_le_log_iff (by positivity : 0 < (k N:ℝ)) hm).mp ((div_le_one hx).mp hu)
    change log N/N ≤ 1/4 at he
    have hg : 4*(k N:ℝ) ≤ N := by
      linarith only [hl,(div_le_iff₀ (show 0 < (N:ℝ) by positivity)).mp he]
    exact_mod_cast hg
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    have hd := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp loglog_atTop
    have hδ : 0 < (1-b)/38 := by linarith
    filter_upwards [hk,pairExtendedLaw_proof,hd.eventually_lt_const hδ,
      ht.eventually_lt_const hδ,loglog_atTop.eventually_gt_atTop 0] with N hn hN hl hu hx
    let L := max (log (log N)) (k N:ℝ)
    have he : log L/log (log N) < (1-b)/38 := by
      unfold L
      rcases le_total (log (log N)) (k N:ℝ) with h|h
      · rwa [max_eq_right h]
      · rw [max_eq_left h]
        exact hl
    have hm : (k N:ℝ) ≤ L := le_max_right ..
    have hm' : 1 ≤ (k N:ℝ) := by exact_mod_cast hn
    apply (lt_div_iff₀ (by positivity)).mpr
    refine lt_of_lt_of_le ?_ (hN L (le_max_left ..) _ hn
      (hm.trans (le_self_pow₀ (hm'.trans hm) (by decide))))
    linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hx).mp he)
      (by positivity : 0 < (k N:ℝ))]
  intro b hb
  have hd := sub_pos.mpr hb
  filter_upwards [hk,hs,pair_half_upper,loglog_atTop.eventually_gt_atTop 0,
    loglog_atTop.eventually_gt_atTop (3/(b-1))] with N hn he hN hx hv
  apply (div_lt_iff₀ (by positivity)).mpr
  refine lt_of_le_of_lt (hN _ he) ?_
  linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hd).mp hv)
    (by exact_mod_cast hn : 0 < (k N:ℝ))]

theorem pairPowerLaw_proof : pairPowerLaw := by
  intro α hα hα'
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm := (isLittleO_log_rpow_atTop (show 0 < α/2 by positivity)).tendsto_div_nhds_zero.comp hl
  have hd := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [pairExtendedLaw_proof,hl.eventually_ge_atTop 1,
    hm.eventually_le_const zero_lt_one,hd.eventually_le_const (by norm_num : (0:ℝ)<1/4),
    eventually_gt_atTop 1] with N hN hx hu he hn k hk ht
  change 1 ≤ log N at hx
  have hx' := zero_lt_one.trans_le hx
  constructor
  · change log N/N ≤ 1/4 at he
    have hw := ht.trans ((rpow_le_rpow_of_exponent_le hx (show α ≤ 1 by linarith)).trans_eq
      (rpow_one _))
    have hg : 4*(k:ℝ) ≤ N := by
      linarith only [hw,(div_le_iff₀ (show 0 < (N:ℝ) by positivity)).mp he]
    exact_mod_cast hg
  · have hv : log (log N) ≤ (log N)^(α/2) :=
      (div_le_one (rpow_pos_of_pos hx' _)).mp hu
    have hh : (k:ℝ) ≤ ((log N)^(α/2))^2 := by
      rw [← rpow_mul_natCast hx'.le,show α/2*↑(2:ℕ) = α by push_cast;ring]
      exact ht
    refine le_trans (le_of_eq ?_) (hN _ hv k hk hh)
    rw [log_rpow hx']
    ring

end RokickiConstant.GapCarry
