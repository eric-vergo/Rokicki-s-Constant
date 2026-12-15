/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagEvenTargets

/-! # Arbitrarily small excess over linear lag loss -/

open Filter Real Finset
namespace RokickiConstant.MarkedMoments

theorem nearLinear_of_even (h : ∀ r : ℕ, 2 ≤ r → primeLagEvenLaw r) : primeLagNearLinearLaw := by
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (2+1/ε)
  have h₁ : (2:ℝ) < r := by linarith only [hr,show 0 < 1/ε by positivity]
  have hp : 0 < 2*(r:ℝ)-1 := by linarith
  have h₂ : (2*(r:ℝ))/(2*r-1) ≤ 1+ε := by
    have hs := (div_le_iff₀ hε).mp (show 1/ε ≤ 2*(r:ℝ)-1 by linarith)
    exact (div_le_iff₀ hp).mpr (by linarith)
  obtain ⟨c,hc,h⟩ := h r (by exact_mod_cast h₁.le)
  refine ⟨c,hc,fun A hA ↦ ?_⟩
  filter_upwards [h A hA] with n hn d hd hh a ha
  exact (hn d hd hh a ha).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) h₂) (Nat.cast_nonneg _))

theorem fixedLagNearLinear_of_shell (h : primeLagNearLinearLaw) : fixedLagNearLinearLaw := by
  intro ε hε
  obtain ⟨c,hc,hs⟩ := h ε hε
  refine ⟨c/3,by positivity,fun d hd ↦ ?_⟩
  have ht : Tendsto (fun N : ℕ ↦ N/2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [ht.eventually (hs 1 zero_le_one),
    ht.eventually ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (d:ℝ)),
    eventually_ge_atTop 2] with N hn hl hN a ha
  have hcard : lagCount (N/2) d a ≤
      #{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} := by
    refine card_le_card (filter_subset_filter _ fun i hi ↦ mem_range.mpr ?_)
    have := mem_Ico.mp hi
    omega
  have hn' : (N:ℝ) ≤ 3 * ((N/2:ℕ):ℝ) := by exact_mod_cast (show N ≤ 3*(N/2) by omega)
  refine le_trans ?_ ((hn d hd (by simpa using hl) a ha).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)))
  linarith only [mul_le_mul_of_nonneg_left hn' hc.le]

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.nearLinear_of_even
#print axioms RokickiConstant.MarkedMoments.fixedLagNearLinear_of_shell
