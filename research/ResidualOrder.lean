/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.ResidualOrderTargets

/-! # A reduced residual controls the ordinary approximation error -/

open Filter Real
namespace RokickiConstant.MixedPower

theorem residual_dominates (x : ℝ) {D : ℕ} {a : ℤ} (ha : 1 ≤ a) (hu : a ≤ D)
    (hc : D.Coprime a.natAbs) : |D*x - a| ≤ weightedResidual x D a := by
  have h : 2 ^ a.natAbs.factorization 2 ≤ (ordCompl[2] D : ℕ) := by
    by_cases hd : 2 ∣ D
    · have h₂ : ¬ 2 ∣ a.natAbs := fun ht ↦ by
        have := Nat.eq_one_of_dvd_coprimes hc hd ht
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd h₂, pow_zero]
      exact Nat.ordCompl_pos 2 (by omega)
    · rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd D Nat.prime_two).mpr (.inr hd)]
      exact (Nat.le_of_dvd (show 0 < a.natAbs by omega) (Nat.ordProj_dvd a.natAbs 2)).trans
        (by omega)
  unfold weightedResidual
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (abs_nonneg _)

theorem reducedResidualOrder_of_order (h : wideOrderLaw) : reducedResidualOrderLaw := by
  intro η hη
  obtain ⟨C,hC,hh⟩ := h η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [hh, eventually_gt_atTop 0] with D hs hd a ha hu hc he
  have hd' : 0 < (D:ℝ) := by positivity
  apply hs a
  rw [sub_div' hd'.ne',mul_comm rokickiConstant, abs_div, abs_of_pos hd',
    rpow_add hd', rpow_one, mul_comm (D:ℝ) ((D:ℝ)^η), ← div_div]
  exact div_le_div_of_nonneg_right ((residual_dominates _ ha hu hc).trans he) hd'.le

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.reducedResidualOrder_of_order
