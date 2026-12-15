/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairPolynomial
import research.GapPairRate

/-! # The leading entropy term for increasing pair lengths -/

open Filter Real Topology
namespace RokickiConstant.GapCarry

private theorem shell_upper :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ log (log N) →
      pairEntropy N k ≤ k*(log (log N)+4) := by
  obtain ⟨η,hη,h⟩ := pairEntropySaving_proof
  filter_upwards [h,shell_length_bound,loglog_atTop.eventually_ge_atTop 4]
    with N hN hs hx k hk
  let l := log (log N)
  change 4 ≤ l at hx
  change 4*l^2 ≤ N at hs
  change (k:ℝ) ≤ l at hk
  have ht : 2*(k:ℝ) < N := by nlinarith
  have ht' : 2*k < N := by exact_mod_cast ht
  have hu : (N:ℝ)*(l+1+log (3/2)-η) ≤ (l+4)*(↑(N-2*k):ℝ) := by
    rw [Nat.cast_sub ht'.le,Nat.cast_mul,Nat.cast_ofNat]
    have hv : 2*(k:ℝ)*(l+4) ≤ N := by
      nlinarith only [hs,mul_le_mul_of_nonneg_right hk (show 0 ≤ l+4 by linarith),
        mul_le_mul_of_nonneg_left hx (show 0 ≤ l by linarith)]
    have hw : log (3/2) ≤ 1 := by
      linarith [log_le_sub_one_of_pos (show (0:ℝ)<3/2 by norm_num)]
    linarith only [hv,mul_le_mul_of_nonneg_left
      (show log (3/2)-η ≤ 1 by linarith) (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  apply (div_le_iff₀ (show 0 < (↑(N-2*k):ℝ) from Nat.cast_pos.mpr (by omega))).mpr
  refine (hN k).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

private theorem relative_defect {C ε l k : ℝ} (hc : 0 < C) (he : 0 < ε)
    (hk : 1 ≤ k) (hl : (C/ε)^6 ≤ l) (h : k^6 ≤ l) :
    C*k^6 ≤ ε*(k*l) := by
  have hp := zero_lt_one.trans_le hk
  rcases le_total (C/ε) k with ht|ht
  · have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) (pow_nonneg hp.le 6)
    linarith only [hs,mul_le_mul_of_nonneg_left h (show 0 ≤ ε*k by positivity)]
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht 5)
    (show 0 ≤ C/ε by positivity)
  have hv : C/ε*k^5 ≤ l := hs.trans (by rw [← pow_succ']; exact hl)
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hv
  linarith only [mul_le_mul_of_nonneg_right hv hp.le]

theorem pairGrowingLaw_proof : pairGrowingLaw := by
  obtain ⟨C,hC,h⟩ := pairUniformLoss_proof
  intro ε hε
  filter_upwards [h,shell_upper,loglog_atTop.eventually_ge_atTop ((C/ε)^6),
    loglog_atTop.eventually_ge_atTop (4/ε)] with N hl hu hN hN' k hk he
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : (k:ℝ) ≤ log (log N) := (le_self_pow₀ hk' (by decide : (6:ℕ) ≠ 0)).trans he
  have hx := zero_lt_one.trans_le (hk'.trans hp)
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor
  · exact le_trans (by linarith only [relative_defect hC hε hk' hN he]) (hl k hk hp)
  · exact (hu k hp).trans (by
      linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hN')
        (Nat.cast_nonneg k : (0:ℝ) ≤ k)])

theorem pairSequenceLaw_proof : pairSequenceLaw := by
  obtain ⟨C,hC,h⟩ := pairUniformLoss_proof
  intro k hk ht
  have he : ∀ᶠ N : ℕ in atTop, (k N:ℝ) ≤ log (log N) := by
    filter_upwards [hk,ht.eventually_le_const zero_lt_one,
      loglog_atTop.eventually_gt_atTop 0] with N hn hu hx
    exact (le_self_pow₀ (by exact_mod_cast hn : 1 ≤ (k N:ℝ)) (by decide : (5:ℕ) ≠ 0)).trans
      ((div_le_one hx).mp hu)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [hk,he,h,loglog_atTop.eventually_gt_atTop 0,
      ht.eventually_lt_const (div_pos (sub_pos.mpr hb) hC)] with N hn hu hl hx hv
    apply (lt_div_iff₀ (by positivity)).mpr
    refine lt_of_lt_of_le ?_ (hl _ hn hu)
    linarith only [mul_lt_mul_of_pos_left ((div_lt_div_iff₀ hx hC).mp hv)
      (by exact_mod_cast hn : 0 < (k N:ℝ))]
  intro b hb
  have hd := sub_pos.mpr hb
  filter_upwards [hk,he,shell_upper,loglog_atTop.eventually_gt_atTop 0,
    loglog_atTop.eventually_gt_atTop (4/(b-1))] with N hn hu hl hx hv
  apply (div_lt_iff₀ (by positivity)).mpr
  refine lt_of_le_of_lt (hl _ hu) ?_
  linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hd).mp hv)
    (by exact_mod_cast hn : 0 < (k N:ℝ))]

end RokickiConstant.GapCarry
