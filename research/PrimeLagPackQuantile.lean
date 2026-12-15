/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPackPrime
import research.PrimeLagPackBadTargets

/-! # A relative-density bound for every prescribed nonempty set of lags -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

theorem quantile_of_core (h : coreLaw) : quantileLaw := by
  intro ε he
  obtain ⟨c,hc,h⟩ := h ε he
  refine ⟨c,hc,fun A ha ↦ ?_⟩
  filter_upwards [h A ha] with n hn D hD S hs hu
  obtain ⟨g,hg,_,d,hd,hc'⟩ := hn D hD S hs hu
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hu hd)
  have h₃ : 0 < (D:ℝ) := by exact_mod_cast h₁.trans h₂
  have h₄ : 0 < (S.card:ℝ) := by exact_mod_cast hs.card_pos
  let u := ((max 1 g : ℕ):ℝ)
  have hp : 0 < u := by unfold u; positivity
  have hx : (S.card:ℝ)/D * u ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one h₃]
    unfold u
    exact_mod_cast hg.card_le hu
  have hy := Real.rpow_le_rpow (by positivity) hx he.le
  rw [Real.mul_rpow (by positivity) hp.le,Real.one_rpow] at hy
  refine ⟨d,hd,fun a ha ↦ ?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (D:ℝ)*u^ε)
  refine le_trans ?_ (hc' a ha)
  rw [Real.rpow_add (by positivity : 0 < (S.card:ℝ)/D),Real.rpow_one]
  have heq : D * u^ε * (c * ((S.card:ℝ)/D * ((S.card:ℝ)/D)^ε) * n) =
      c * S.card * n * (((S.card:ℝ)/D)^ε * u^ε) := by field_simp
  rw [heq]
  exact mul_le_of_le_one_right (by positivity) hy

private theorem half_scale (A : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop, (log N)^A ≤ (log ((N/2:ℕ):ℝ))^(2*A) := by
  have ht : Tendsto (fun N : ℕ ↦ N/2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [ht.eventually (log_top.eventually_ge_atTop 3),
    eventually_ge_atTop 2] with N hl hn
  let n := N/2
  have hp : 0 < n := by unfold n; omega
  have h₀ : 0 < (N:ℝ) := by positivity
  have h₁ := Real.log_le_log h₀ (show (N:ℝ) ≤ 3*n by exact_mod_cast (show N ≤ 3*n by
    unfold n; omega))
  rw [Real.log_mul (by norm_num) (by positivity)] at h₁
  change 3 ≤ log n at hl
  change _ ≤ (log n)^(2*A)
  rw [Real.rpow_mul (by linarith : 0 ≤ log n),Real.rpow_two]
  refine Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) ?_ ha
  nlinarith only [hl,h₁,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem prefix_of_quantile (h : quantileLaw) : prefixQuantileLaw := by
  intro ε he
  obtain ⟨c,hc,h⟩ := h ε he
  refine ⟨c/3,by positivity,fun A ha ↦ ?_⟩
  have ht : Tendsto (fun N : ℕ ↦ N/2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [ht.eventually (h (2*A) (by positivity)),half_scale A ha,
    eventually_ge_atTop 2] with N hn hl hN D hD S hs hu
  obtain ⟨d,hd,h⟩ := hn D (hD.trans hl) S hs hu
  refine ⟨d,hd,fun a ha ↦ ?_⟩
  have hcard : lagCount (N/2) d a ≤
      #{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} := by
    refine card_le_card (filter_subset_filter _ fun i hi ↦ mem_range.mpr ?_)
    have := mem_Ico.mp hi
    omega
  have hn' : (N:ℝ) ≤ 3 * ((N/2:ℕ):ℝ) := by exact_mod_cast (show N ≤ 3*(N/2) by omega)
  refine le_trans ?_ ((h a ha).trans (Nat.cast_le.mpr hcard))
  linarith only [mul_le_mul_of_nonneg_left hn'
    (by positivity : 0 ≤ c * ((S.card:ℝ)/D)^(1+ε))]

end RokickiConstant.MarkedMoments.Lag.Packing
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.quantile_of_core
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.prefix_of_quantile
