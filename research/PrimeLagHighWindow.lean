/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighCenter
import research.PrimeLagSideScale
import research.PrimeLagHighRate

/-! # Weighted even moments at polynomial logarithmic widths -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open Filter
variable {r : ℕ}

private theorem normalize_even {L c N H K : ℝ} (hl : 0 < L) (hc : 0 ≤ c)
    (hn : 0 ≤ N) (hh : 0 ≤ H) (hk : 0 ≤ K) (he : c*L ≤ 2) :
    L^r * (c^(2*r) * (3^(2*r) * (K*N*L^r*(H+L)^r))) ≤
      (2^(2*r)*3^(2*r)*K)*N*(H+L)^r := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg hc hl.le) he (2*r)
  refine le_trans (b := (c*L)^(2*r) * (3^(2*r)*K*N*(H+L)^r))
    (le_of_eq (by rw [mul_pow]; ring)) ?_
  exact (mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ 3^(2*r)*K*N*(H+L)^r)).trans_eq (by ring)

theorem windowLaw_of_side (hr : 2 ≤ r) (hs : sideLaw r) : windowLaw r := by
  obtain ⟨C,hC,h⟩ := hs
  let K := C+(43*exp 2)^(2*r)+C
  have hk : 0 < K := by unfold K; positivity
  refine ⟨2^(2*r)*3^(2*r)*K,by positivity,fun A ↦ ?_⟩
  filter_upwards [h A,log_power_le A,center_mass hr,scale_bound,log_top.eventually_ge_atTop 1]
    with n hu hw hc hl hl' H hH
  have hL := zero_lt_one.trans_le hl'
  have hP : H ≤ oddPrime n :=
    le_trans (by exact_mod_cast hH.trans hw : H ≤ n) (shell_start n).le
  let P := intervalPrimes (oddPrime n) (oddPrime (2*n))
  have h₁ (t : ℕ) (ht : t ≤ H) (right : Bool) :
      ∑ p ∈ P, side r n t right p ^ (2*r) ≤ C * n * (log n)^r * (H + log n)^r := by
    refine (hu t ((Nat.cast_le.mpr ht).trans hH) right).trans ?_
    gcongr
  have h₂ : ∑ _p ∈ P, (43 * exp 2)^(2*r) * (log n)^(2*r) ≤
      (43 * exp 2)^(2*r) * n * (log n)^r * (H+log n)^r := by
    rw [sum_const,nsmul_eq_mul,show P.card = n from interval_count _]
    refine le_trans (b := (43 * exp 2)^(2*r) * n * (log n)^r * (log n)^r)
      (le_of_eq (by ring)) ?_
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₃ (t : ℕ) (ht : t ∈ range H) :
      (log n)^r * (∑ p ∈ P, windowTest n H (level r n) 20 (p+t)^(2*r)) ≤
        (2^(2*r)*3^(2*r)*K)*n*(H+log n)^r := by
    have h₄ := mem_range.mp ht
    have h₅ := sum_le_sum fun p hp ↦ window_bound (hc := hc p hp) hp h₄ hP
    rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib] at h₅
    refine le_trans ?_ (normalize_even hL (show 0 ≤ scale n by unfold scale testScale; positivity)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hk.le hl)
    refine mul_le_mul_of_nonneg_left (h₅.trans ?_) (pow_nonneg hL.le r)
    have hs₀ : 0 ≤ scale n := by unfold scale testScale; positivity
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    refine (add_le_add (add_le_add (h₁ (H-t-1) (by omega) false) h₂) (h₁ t h₄.le true)).trans_eq ?_
    unfold K
    ring
  rw [weighted_even_sum,mul_comm _ ((log n)^r),mul_sum]
  refine (sum_le_sum h₃).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  ring

theorem windowLaw_of_progressions (hr : 2 ≤ r) (hb : lagProgressions) : windowLaw r :=
  windowLaw_of_side hr (sideLaw_of_rate hr (rate_of_progressions hr hb le_rfl))

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.windowLaw_of_progressions
