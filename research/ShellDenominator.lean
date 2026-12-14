/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShellScale
import research.BalancedShell

/-! # Uniform quantitative escape for all odd parts -/

open Filter Real
namespace RokickiConstant.Stammer

private theorem small_factor {a : ℤ} {n q : ℕ}
    (hq : 1 < q) (hodd : q.Coprime 2) (ha : q.Coprime a.natAbs)
    (hclose : |rokickiConstant - (a : ℝ) / ((2 : ℝ) ^ n * q)| < 1 / ((2 : ℝ) ^ n * q) ^ 2)
    (hb : ∀ P : ℕ, 0 < P → P ≤ q → 2 ^ P ≡ 1 [MOD q] → gridExcess a q P = 0)
    {k : ℕ} (hk : k ≤ n) : |excess n k| ≤ q := by
  obtain ⟨hP, hmod⟩ := rootGrid_order_period (by omega : 0 < q) hodd
  have hpq := rootGrid_order_le (by omega : 0 < q) hodd
  have hlen : n ≤ Nat.log 2 (2 ^ n * q) :=
    (Nat.le_log_iff_pow_le (by decide) (by positivity)).mpr
      (Nat.le_mul_of_pos_right _ (by omega))
  exact (balanced_prefix hq hodd ha hclose hP hmod (hb _ hP hpq hmod)
    (hk.trans hlen)).trans (Nat.cast_le.mpr hpq)

theorem allDenominatorLaw_of_excursion (hs : shellExcursion) (hu : unbalancedGridEscape) :
    allDenominatorLaw := by
  obtain ⟨c, hc, he⟩ := hs
  obtain ⟨b, hb, hu⟩ := unbalancedDenominator_of_escape hu
  let d := min c (min 1 b)
  have hd : 0 < d := by unfold d; positivity
  have hl := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (he.and (eventually_no_dyadic.and (hl.and (eventually_ge_atTop 2))))
  refine ⟨d/2, by positivity, ?_⟩
  filter_upwards [hu, eventually_gt_atTop (2 ^ K * K), eventually_gt_atTop 1] with
    D hU hD hD1 a ha hclose
  by_cases hB : unbalancedReducedOrbit a D
  · have hdb : d / 2 ≤ b := by
      have : d ≤ b := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    exact (exp_monotone (mul_le_mul_of_nonneg_right hdb (sqrt_nonneg _))).trans
      (hU a ha hB hclose)
  let q := ordCompl[2] D
  let n := D.factorization 2
  have hfac : 2 ^ n * q = D := Nat.ordProj_mul_ordCompl_eq_self D 2
  have hfac' : (2 : ℝ) ^ n * q = D := by exact_mod_cast hfac
  have hq : 0 < q := Nat.pos_of_ne_zero fun he ↦ by rw [he, mul_zero] at hfac; omega
  have hodd : q.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two (by omega : D ≠ 0)).symm
  let t := max n q
  obtain ⟨hex, hdy, hlog, ht⟩ := hK t (large_factor hD hfac)
  change 1 ≤ log (t : ℝ) at hlog
  have hdt : D ≤ 2 ^ t * t := hfac.ge.trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (le_max_left _ _)) (le_max_right _ _))
  have hl' := factor_scale hD1 ht hdt
  refine le_trans (exp_monotone (show d / 2 * sqrt (log (log D)) ≤ d * sqrt (log t) by
    nlinarith [mul_le_mul_of_nonneg_left hl' hd.le])) ?_
  rcases le_total n q with hn | hn
  · have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have ht1 : 1 ≤ sqrt (log t) := by simpa using sqrt_le_sqrt hlog
    have he' : d * sqrt (log t) ≤ log t := by
      nlinarith [sq_sqrt (by linarith : 0 ≤ log t),
        mul_le_mul_of_nonneg_right (hd1.trans ht1) (sqrt_nonneg (log t))]
    refine (exp_monotone he').trans ?_
    rw [exp_log (by exact_mod_cast (by omega : 0 < t))]
    exact Nat.cast_le.mpr (max_le hn le_rfl)
  · have ht' : t = n := max_eq_left hn
    rw [ht'] at hex hdy ⊢
    rw [← hfac'] at hclose
    have hq1 : 1 < q := by
      by_contra! hnq
      rw [show q = 1 by omega, Nat.cast_one, mul_one] at hclose
      exact (hdy a).not_ge hclose.le
    obtain ⟨k, hk, hlarge⟩ := hex
    have hb' (P : ℕ) (hp : 0 < P) (hpq : P ≤ q) (hm : 2 ^ P ≡ 1 [MOD q]) :
        gridExcess a q P = 0 := by
      by_contra hne
      exact hB ⟨hq1, P, hp, hpq, hm, hne⟩
    exact (exp_monotone (mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _))).trans
      (hlarge.le.trans (small_factor hq1 hodd
        (ha.symm.coprime_dvd_right (Nat.ordCompl_dvd D 2)).symm hclose hb' hk))

theorem allConvergentLaw_of_denominator (h : allDenominatorLaw) : allConvergentLaw := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨c, hc, ?_⟩
  filter_upwards [he] with D hD i hi
  subst D
  apply hD _ (rokickiConstant.convergent i).reduced.symm
  rw [← Rat.cast_def]
  exact strict_convergent_error irrational_rokickiConstant' i

end RokickiConstant.Stammer
