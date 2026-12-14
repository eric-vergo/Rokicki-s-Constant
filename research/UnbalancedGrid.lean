/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.UnbalancedGridTargets
import research.RootGridGrowth

/-! # Transfer of the classical prime discrepancy to unbalanced rational approximants -/

open Filter Real
open scoped Topology

namespace RokickiConstant.Stammer

/-- An unbalanced rational orbit transfers the inverse period threshold to the
denominator, across every positive odd part simultaneously. -/
theorem unbalancedGridEscape_of_period (h : macroscopicPeriodLaw) : unbalancedGridEscape := by
  obtain ⟨c,hc,hs⟩ := h
  have ht : Tendsto (fun L : ℕ ↦ 2*L) atTop atTop :=
    tendsto_atTop_mono (fun L ↦ by omega : ∀ L : ℕ, L ≤ 2*L) tendsto_id
  have hl := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨c,hc,?_⟩
  filter_upwards [ht.eventually (hs (1/4) (by norm_num)), hl.eventually_ge_atTop c,
    eventually_ge_atTop 2] with L hL hbig h₂
  intro a n q P hq hodd ha hlen hP hPq hmod hB hclose
  have hLpos : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hlog := log_nonneg (by exact_mod_cast (by omega : 1 ≤ L) : (1:ℝ) ≤ L)
  by_cases hpL : L < P
  · have hsqrt : c * sqrt (log L) ≤ log L := by
      change c ≤ sqrt (log L) at hbig
      nlinarith [sq_sqrt hlog, mul_le_mul_of_nonneg_right hbig (sqrt_nonneg (log L))]
    calc
      _ ≤ exp (log L) := exp_monotone hsqrt
      _ = _ := exp_log hLpos
      _ ≤ _ := by exact_mod_cast (by omega : L ≤ q)
  · obtain ⟨R,hend,hhalf,hmatch,hcopies⟩ :=
      rootGrid_macroscopic_copies hq hodd ha hlen hP (by omega) hmod hclose
    have hn : n ≤ L := by
      rw [← hlen]
      apply (Nat.le_log_iff_pow_le (by decide : 1<2) (by positivity)).2
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hp := hL n P R (by omega) (by
      push_cast
      have : (L:ℝ) ≤ 2*((R:ℝ)*P) := by exact_mod_cast hhalf
      linarith) (hmatch.trans_ne hB) hcopies
    calc
      _ ≤ exp (c * sqrt (log ((2*L : ℕ):ℝ))) := by
        gcongr
        exact_mod_cast (by omega : L ≤ 2*L)
      _ ≤ _ := hp
      _ ≤ _ := by exact_mod_cast hPq

end RokickiConstant.Stammer
