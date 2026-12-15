/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMersenneRange

/-! # Both directions of switching at growing lags in a shell and a prefix -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

theorem excessSwitchLaw_proof : excessSwitchLaw := by
  obtain ⟨κ,hκ,ht⟩ := discrepancy_range
  refine ⟨κ,hκ,?_⟩
  filter_upwards [ht,eventually_ge_atTop 2] with n hn h₂ P hp hP M D h B hM hD hh hh' hB hB'
    hd u hu hw y hy S a ha
  obtain ⟨E,he,herr⟩ := hn P hP
  have lower (m : ℕ) (hm : m ≤ n) (hm' : n ≤ 3*m) :
      S*m ≤ 24*(P:ℝ)^2*count y m m h a := by
    obtain ⟨μ,f,hf,hμ,hf'⟩ :=
      uniformBudgetLaw_proof m P M D h B hp hM hD hh hh' hB hB' hd u hu hw y hy a ha
    have hr : (n:ℝ) ≤ 3*m := by exact_mod_cast hm'
    exact absorb_excess hp hf hμ (fun j hj ↦ he j (by omega)) hf' (by linarith)
  refine ⟨lower n le_rfl (by omega),?_⟩
  have h₀ : (n:ℝ) ≤ 3*((n/2:ℕ):ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  have h₁ : count y (n/2) (n/2) h a ≤ count y 0 n h a := by
    refine card_le_card (filter_subset_filter _ ?_)
    intro i hi
    have := mem_Ico.mp hi
    exact mem_Ico.mpr (by omega)
  have h₃ := (lower (n/2) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) (by positivity))
  linarith only [h₃,mul_le_mul_of_nonneg_left h₀ (show 0 ≤ S from abs_nonneg _)]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.excessSwitchLaw_proof
