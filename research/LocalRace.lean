/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LocalRaceScale
import research.LocalPeriod
import research.RaceDenominator

/-! # One prime progression estimate suffices for all reduced denominators -/

open Filter Real

namespace RokickiConstant.Stammer

open MarkedMoments

private theorem bit_length_lt {n q : ℕ} (hq : 1 < q) :
    Nat.log 2 (2^n*q) < n+q := by
  apply Nat.log_lt_of_lt_pow (by positivity)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self (by decide : 1 < 2)) (by positivity)

private theorem root_log_le {L t : ℕ} (hl : 0 < L) (ht : 2 ≤ t) (h : L ≤ 2*t) :
    sqrt (log L) ≤ 2 * sqrt (log t) := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have he := log_le_log (by exact_mod_cast hl : (0 : ℝ) < L)
    (by exact_mod_cast h : (L : ℝ) ≤ 2 * t)
  rw [log_mul (by norm_num) (by positivity)] at he
  have hs := log_le_log (by norm_num : (0 : ℝ) < 2) ht'
  have hl' := log_nonneg (show (1 : ℝ) ≤ t by linarith)
  refine (sqrt_le_sqrt (show log L ≤ 4 * log t by linarith)).trans_eq ?_
  rw [sqrt_mul (by norm_num), show sqrt 4 = 2 by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 4), sqrt_nonneg 4]]

theorem unbalancedGridEscape_of_local {H R B Y Z : ℕ → ℕ} {V : ℕ → ℝ} {θ η : ℝ}
    (h : raceLogInput H R B Y Z V θ) (hθ : 0 < θ) (hη : 0 < η)
    (hw : ∀ᶠ n : ℕ in atTop, exp (η * sqrt (log n)) ≤ H n) : unbalancedGridEscape := by
  let b := η / 4
  have hb : 0 < b := by unfold b; positivity
  have ht := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((eventually_local_period h hθ hη hw).and
    ((ht.eventually_ge_atTop b).and (eventually_ge_atTop 2)))
  refine ⟨b/2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (2*K)] with L hL a n q P hq ho ha he hp hpq hm hu hc
  let t := max n q
  have hl := bit_length_lt (n := n) hq
  have hlt : L ≤ 2*t := by unfold t; omega
  obtain ⟨hloc,hb',ht'⟩ := hK t (by omega)
  change b ≤ sqrt (log t) at hb'
  have hs := root_log_le (by omega : 0 < L) ht' hlt
  refine le_trans (exp_monotone (show b / 2 * sqrt (log L) ≤ b * sqrt (log t) by
    nlinarith [mul_le_mul_of_nonneg_left hs hb.le])) ?_
  rcases le_total n q with hn | hn
  · have hl' : 0 ≤ log t := log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
    have hle : b * sqrt (log t) ≤ log t := by
      nlinarith [sq_sqrt hl', mul_le_mul_of_nonneg_right hb' (sqrt_nonneg (log t))]
    refine (exp_monotone hle).trans ?_
    rw [exp_log (by exact_mod_cast (show 0 < t by omega))]
    exact Nat.cast_le.mpr (max_le hn le_rfl)
  · rw [show t = n from max_eq_left hn] at hloc ⊢
    obtain ⟨hy,hyz,hz,hv,hp'⟩ := hloc
    have hcount := localPeriodLaw_proof a n q P _ _ _ hq ho ha hp (hpq.trans hn) hm hu hc
      hy hyz hz hv
    exact (hp' P hcount).trans (Nat.cast_le.mpr hpq)

theorem localRaceLaw_proof : localRaceLaw := by
  rintro H R B Y Z V θ h hθ ⟨η,hη,hw⟩
  have hu := unbalancedGridEscape_of_local h hθ hη hw
  have he := ((raceDenominatorLaw_proof.2 H R B Y Z V θ h hθ ⟨η,hη,hw⟩).2.1)
  have hd := allDenominatorLaw_of_excursion he hu
  exact ⟨hu,he,hd,allConvergentLaw_of_denominator hd⟩

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.localRaceLaw_proof
