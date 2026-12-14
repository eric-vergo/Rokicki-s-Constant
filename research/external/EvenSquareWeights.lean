/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareProduct
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Almost sure control of the number of deleted digits -/

open MeasureTheory Finset
namespace RokickiConstant.EvenSquares

/-- Each prime divisor has weight equal to the reciprocal square root of its
one-based index among the odd primes. -/
noncomputable def charge (i : ℕ) (ω : Stream) : ℝ :=
  if ω (i + 1) = 0 then (Real.sqrt (i + 1))⁻¹ else 0

theorem charge_nonneg (i : ℕ) (ω : Stream) : 0 ≤ charge i ω := by
  unfold charge
  split <;> positivity

private theorem charge_integrable (i : ℕ) : Integrable (charge i) streamLaw := by
  have hm : MeasurableSet {ω : Stream | ω (i + 1) = 0} :=
    (measurable_pi_apply _) (measurableSet_singleton _)
  have he : charge i = {ω : Stream | ω (i + 1) = 0}.indicator
      (fun _ ↦ (Real.sqrt (i + 1))⁻¹) := by
    funext ω
    simp only [charge, Set.indicator, Set.mem_ofPred_eq]
  rw [he]
  exact (integrable_const _).indicator hm

private theorem mean_charge (i : ℕ) :
    (∫ ω, charge i ω ∂streamLaw) ≤ (((i + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hm : MeasurableSet {ω : Stream | ω (i + 1) = 0} :=
    (measurable_pi_apply _) (measurableSet_singleton _)
  have he : (∫ ω, charge i ω ∂streamLaw) =
      streamLaw.real {ω | ω (i + 1) = 0} * (Real.sqrt (i + 1))⁻¹ :=
    by simpa only [charge, Set.indicator, Set.mem_ofPred_eq, smul_eq_mul] using
      integral_indicator_const (μ := streamLaw) (Real.sqrt (i + 1))⁻¹ hm
  have h₃ := oddPrime_strictMono.add_le_nat i 0
  rw [oddPrime_zero, add_zero] at h₃
  have hle : (i : ℝ) + 1 ≤ base (i + 1) := by
    exact_mod_cast (show i + 1 ≤ oddPrime i by omega)
  rw [he, Measure.real, coord_zero, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_add, Nat.cast_one, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, mul_inv]
  gcongr

/-- Summability holds almost surely since the expected charges are bounded by
the terms of the convergent series with exponent three halves. -/
theorem summable_charge : ∀ᵐ ω ∂streamLaw, Summable (fun i ↦ charge i ω) := by
  have hs : Summable fun i ↦ ∫ ω, charge i ω ∂streamLaw := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    exact Summable.of_nonneg_of_le (fun i ↦ integral_nonneg (charge_nonneg i))
      mean_charge ((summable_nat_add_iff 1).mpr h)
  have hm (i : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (charge i ω)) := by
    have hx : Measurable (charge i) :=
      Measurable.ite ((measurable_pi_apply _) (measurableSet_singleton _))
        measurable_const measurable_const
    exact hx.ennreal_ofReal
  have ht : (∫⁻ ω, ∑' i, ENNReal.ofReal (charge i ω) ∂streamLaw) ≠ ⊤ := by
    rw [lintegral_tsum (fun i ↦ (hm i).aemeasurable)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (charge_integrable _)
      (Filter.Eventually.of_forall (charge_nonneg _))]
    exact hs.tsum_ofReal_lt_top.ne
  filter_upwards [ae_lt_top (Measurable.tsum hm) ht] with ω hω
  simpa only [ENNReal.toReal_ofReal (charge_nonneg _ ω)] using ENNReal.summable_toReal hω.ne

end RokickiConstant.EvenSquares
