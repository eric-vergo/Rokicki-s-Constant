/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandCenter
import research.PrimeLagSideScale

/-! # The fourth moment weighted by actual window counts -/

open Real Finset Filter
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem normalize_fourth {L c N H K : ℝ} (hl : 0 < L) (hc : 0 ≤ c)
    (hn : 0 ≤ N) (hk : 0 ≤ K) (he : c*L ≤ 2) :
    L^2 * (c^4 * (27 * (K*N*L^2*(H+L)^2))) ≤ (16*27*K)*N*(H+L)^2 := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg hc hl.le) he 4
  refine le_trans (b := (c*L)^4 * (27*K*N*(H+L)^2)) (le_of_eq (by ring)) ?_
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 27*K*N*(H+L)^2)).trans_eq (by ring)

theorem windowFourth_of_side (hs : sideFourthLaw) : windowFourthLaw := by
  obtain ⟨C,hC,h⟩ := hs
  let K := C+(43*exp 2)^4+C
  have hk : 0 < K := by unfold K; positivity
  refine ⟨16*27*K,by positivity,fun A ↦ ?_⟩
  filter_upwards [h A,log_power_le A,center_mass,scale_bound,log_top.eventually_ge_atTop 1]
    with n hu hw hc hl hl' H hH
  have hL := zero_lt_one.trans_le hl'
  have hP : H ≤ oddPrime n :=
    le_trans (by exact_mod_cast hH.trans hw : H ≤ n) (shell_start n).le
  let P := intervalPrimes (oddPrime n) (oddPrime (2*n))
  have h₁ (t : ℕ) (ht : t ≤ H) (right : Bool) :
      ∑ p ∈ P, rawSide n t right p ^ 4 ≤ C * n * (log n)^2 * (H + log n)^2 := by
    refine (hu t ((Nat.cast_le.mpr ht).trans hH) right).trans ?_
    gcongr
  have h₂ : ∑ _p ∈ P, (43 * exp 2)^4 * (log n)^4 ≤
      (43 * exp 2)^4 * n * (log n)^2 * (H+log n)^2 := by
    rw [sum_const,nsmul_eq_mul,show P.card = n from interval_count _]
    refine le_trans (b := (43 * exp 2)^4 * n * (log n)^2 * (log n)^2)
      (le_of_eq (by ring)) ?_
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₃ (t : ℕ) (ht : t ∈ range H) :
      (log n)^2 * (∑ p ∈ P, windowTest n H (depth n) 20 (p+t)^4) ≤
        (16*27*K)*n*(H+log n)^2 := by
    have h₄ := mem_range.mp ht
    have h₅ := sum_le_sum fun p hp ↦ window_bound (hc := hc p hp) hp h₄ hP
    rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib] at h₅
    refine le_trans ?_ (normalize_fourth hL (show 0 ≤ scale n by unfold scale testScale; positivity)
      (Nat.cast_nonneg _) hk.le hl)
    refine mul_le_mul_of_nonneg_left (h₅.trans ?_) (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (by positivity)
    refine (add_le_add (add_le_add (h₁ (H-t-1) (by omega) false) h₂) (h₁ t h₄.le true)).trans_eq ?_
    unfold K
    ring
  rw [weighted_fourth_sum,mul_comm _ ((log n)^2),mul_sum]
  refine (sum_le_sum h₃).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  ring

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.windowFourth_of_side
