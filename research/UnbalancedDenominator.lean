/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.UnbalancedGrid
import research.ConvergentError
import RokickiConstant.General.Irrational

/-! # Odd parts in terms of the reduced denominator itself -/

open Filter Real
open scoped Topology

namespace RokickiConstant.Stammer

private theorem tendsto_binary_length : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop (2^i)] with D hD
  exact (Nat.le_log_iff_pow_le (by decide) (by have := Nat.two_pow_pos i; omega)).2 hD

private theorem loglog_le {D L : ℕ} (hD : 1 < D) (hL : 2 ≤ L) (he : Nat.log 2 D = L) :
    log (log D) ≤ 2 * log L := by
  have hlog₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hle := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
  rw [he] at hle
  have h₁ := log_le_log (by exact_mod_cast (by omega : 0<D) : (0:ℝ)<D)
    (show (D:ℝ) ≤ (2:ℝ)^(L+1) by exact_mod_cast hle.le)
  rw [log_pow] at h₁
  have h₂ : log D ≤ (L:ℝ)^2 := by
    push_cast at h₁
    have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [mul_le_mul_of_nonneg_left hlog₂ (show 0 ≤ (L:ℝ)+1 by positivity),
      mul_nonneg (sub_nonneg.mpr hL') (Nat.cast_nonneg L)]
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← log_pow]
  exact log_le_log (log_pos (by exact_mod_cast hD)) h₂

/-- The period test for a signed numerator's odd-denominator orbit.
The subfamily excludes a dyadic denominator and requires a genuine digit imbalance. -/
def unbalancedReducedOrbit (a : ℤ) (D : ℕ) : Prop :=
  let q := ordCompl[2] D
  1 < q ∧ ∃ P : ℕ, 0 < P ∧ P ≤ q ∧ 2^P ≡ 1 [MOD q] ∧ gridExcess a q P ≠ 0

/-- Odd doubling order supplies the required signed excess for every numerator. -/
theorem unbalancedReducedOrbit_of_odd_order {D : ℕ} (hD : D ≠ 0) (a : ℤ)
    (hq : 1 < ordCompl[2] D)
    (hp : Odd (orderOf (ZMod.unitOfCoprime 2 (Nat.coprime_ordCompl Nat.prime_two hD)))) :
    unbalancedReducedOrbit a D := by
  have h₂ := (Nat.coprime_ordCompl Nat.prime_two hD).symm
  have hper := rootGrid_order_period (by omega : 0 < ordCompl[2] D) h₂
  exact ⟨hq,_,hper.1,rootGrid_order_le (by omega) h₂,hper.2,gridExcess_ne_zero_of_odd _ _ hp⟩

/-- Express the exponential restriction directly in terms of D and its odd part,
uniformly over signed reduced numerators. -/
theorem unbalancedDenominator_of_escape (h : unbalancedGridEscape) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, ∀ a : ℤ,
      D.Coprime a.natAbs → unbalancedReducedOrbit a D →
      |rokickiConstant - (a:ℝ)/D| < 1/(D:ℝ)^2 →
      exp (c * sqrt (log (log D))) ≤ (ordCompl[2] D : ℕ) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [tendsto_binary_length.eventually he, tendsto_binary_length.eventually_ge_atTop 2,
    eventually_ge_atTop 2] with D hE hL hD a ha hB hclose
  let q := ordCompl[2] D
  let n := D.factorization 2
  have hfac : 2^n*q = D := Nat.ordProj_mul_ordCompl_eq_self D 2
  have hfac' : (2:ℝ)^n*q = D := by exact_mod_cast hfac
  obtain ⟨hq,P,hP,hPq,hmod,hB⟩ := hB
  have hq₂ : q.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two (by omega : D≠0)).symm
  have hb := hE a n q P hq hq₂ (ha.symm.coprime_dvd_right (Nat.ordCompl_dvd D 2)).symm
    (by rw [hfac]) hP hPq hmod hB (by rwa [hfac'])
  have hlog := loglog_le (by omega : 1 < D) hL rfl
  let L := Nat.log 2 D
  have h₀ : 0 ≤ log L := log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.log 2 D))
  have hr : sqrt (log (log D)) ≤ 2*sqrt (log L) := calc
    _ ≤ sqrt (4*log L) := sqrt_le_sqrt (by change log (log D) ≤ 2*log L at hlog; linarith)
    _ = _ := by rw [sqrt_mul (by norm_num), show sqrt 4 = 2 by
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4), sqrt_nonneg 4]]
  exact (exp_monotone (by nlinarith [mul_le_mul_of_nonneg_left hr hc.le] :
    c/2*sqrt (log (log D)) ≤ c*sqrt (log L))).trans hb

/-- With the square-root AP estimate, express the sharper bound using the
ordinary natural logarithms of the denominator and its literal odd part. -/
theorem rootDenominator_of_AP {main : ℕ → ℝ} (h : rootAPEstimate main) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ a : ℤ,
      D.Coprime a.natAbs → unbalancedReducedOrbit a D →
      |rokickiConstant - (a:ℝ)/D| < 1/(D:ℝ)^2 →
      sqrt (log D) ≤ C * (ordCompl[2] D : ℕ) * (sqrt (log (log D)) * log (log D)) := by
  obtain ⟨C,hC,he⟩ := rootOddPartBound_of_AP h
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [tendsto_binary_length.eventually he, tendsto_binary_length.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    eventually_ge_atTop 2] with D hE hL hlogD hD a ha hB hclose
  change 2 ≤ log (D : ℝ) at hlogD
  let L := Nat.log 2 D
  let q := ordCompl[2] D
  let n := D.factorization 2
  have hfac : 2^n*q = D := Nat.ordProj_mul_ordCompl_eq_self D 2
  have hfac' : (2:ℝ)^n*q = D := by exact_mod_cast hfac
  obtain ⟨hq,P,hP,hPq,hmod,hB⟩ := hB
  have hb := hE a n q P hq (Nat.coprime_ordCompl Nat.prime_two (by omega : D≠0)).symm
    (ha.symm.coprime_dvd_right (Nat.ordCompl_dvd D 2)).symm (by rw [hfac])
    hP hPq hmod hB (by rwa [hfac'])
  change sqrt L ≤ C*q*(sqrt (log L)*log L) at hb
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hD' : (0:ℝ) < D := by exact_mod_cast (by omega : 0<D)
  have hupper := log_le_log hD' (show (D:ℝ) ≤ (2:ℝ)^(L+1) by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) D).le)
  have hlower := log_le_log (by positivity : 0 < (2:ℝ)^L)
    (show (2:ℝ)^L ≤ D by exact_mod_cast Nat.pow_log_le_self 2 (by omega : D≠0))
  rw [log_pow] at hlower hupper
  push_cast at hupper
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have habs : log D ≤ 4*L := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0≤(L:ℝ)+1 by positivity)]
  have hl : log L ≤ 2 * log (log D) := by
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← log_pow]
    apply log_le_log (by positivity)
    have hhalf : (1/2:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg L),
      mul_nonneg (sub_nonneg.mpr hlogD) (by linarith : 0 ≤ log D)]
  have hs (x y : ℝ) (_hy : 0 ≤ y) (hxy : x ≤ 4*y) : sqrt x ≤ 2*sqrt y := by
    calc
      _ ≤ sqrt (4*y) := sqrt_le_sqrt hxy
      _ = _ := by rw [sqrt_mul (by norm_num), show sqrt 4 = 2 by
        nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4), sqrt_nonneg 4]]
  have hy : 0 ≤ log (log D) := log_nonneg (by linarith)
  have hls := hs _ _ hy (by linarith : log L ≤ 4*log (log D))
  have hscale : sqrt (log L)*log L ≤ (2*sqrt (log (log D)))*(2*log (log D)) := by
    gcongr
  calc
    _ ≤ 2*sqrt L := hs _ _ (Nat.cast_nonneg L) habs
    _ ≤ 2*(C*q*(sqrt (log L)*log L)) := by gcongr
    _ ≤ 2*(C*q*((2*sqrt (log (log D)))*(2*log (log D)))) := by gcongr
    _ = _ := by dsimp [q]; ring

/-- The standard non-strict quadratic bound is strict for an irrational target,
because both possible endpoints are rational. -/
theorem strict_convergent_error {x : ℝ} (hx : Irrational x) (i : ℕ) :
    |x - x.convergent i| < 1/((x.convergent i).den : ℝ)^2 := by
  let r := x.convergent i
  apply lt_of_le_of_ne (ThirdGrid.abs_sub_convergent_le hx i)
  change |x - r| ≠ 1/(r.den : ℝ)^2
  intro he
  rcases le_total (0:ℝ) (x-r) with hp | hp
  · rw [abs_of_nonneg hp] at he
    apply hx.ne_rat (r + 1/(r.den:ℚ)^2)
    push_cast
    linarith
  · rw [abs_of_nonpos hp] at he
    apply hx.ne_rat (r - 1/(r.den:ℚ)^2)
    push_cast
    linarith

/-- Every ordinary convergent whose reduced denominator is sufficiently large and
whose actual repetend is unbalanced satisfies the same restriction. -/
theorem unbalancedConvergents_of_escape (h : unbalancedGridEscape) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, ∀ i : ℕ,
      let r := rokickiConstant.convergent i
      r.den = D → unbalancedReducedOrbit r.num D →
      exp (c * sqrt (log (log D))) ≤ (ordCompl[2] D : ℕ) := by
  obtain ⟨c,hc,he⟩ := unbalancedDenominator_of_escape h
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with D hD i
  dsimp only
  rintro rfl hB
  apply hD _ (rokickiConstant.convergent i).reduced.symm hB
  rw [← Rat.cast_def]
  exact strict_convergent_error irrational_rokickiConstant' i

/-- Ordinary convergent version of the square-root denominator restriction. -/
theorem rootConvergents_of_AP {main : ℕ → ℝ} (h : rootAPEstimate main) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ i : ℕ,
      let r := rokickiConstant.convergent i
      r.den = D → unbalancedReducedOrbit r.num D →
      sqrt (log D) ≤ C * (ordCompl[2] D : ℕ) * (sqrt (log (log D)) * log (log D)) := by
  obtain ⟨C,hC,he⟩ := rootDenominator_of_AP h
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with D hD i
  dsimp only
  rintro rfl hB
  apply hD _ (rokickiConstant.convergent i).reduced.symm hB
  rw [← Rat.cast_def]
  exact strict_convergent_error irrational_rokickiConstant' i

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.rootDenominator_of_AP
#print axioms RokickiConstant.Stammer.rootConvergents_of_AP
