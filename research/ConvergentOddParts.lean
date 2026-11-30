/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GridDenominators
import research.ConvergentError

/-! # Odd parts of reduced continued-fraction denominators -/

open Real Filter Topology GenContFract

namespace RokickiConstant.ThirdGrid

/-- Assuming the fixed-size short-interval prime cluster theorem, the odd parts of
the reduced denominators of the actual convergents of Rokicki's constant tend to infinity. -/
theorem tendsto_oddPart_convergent (h : ∀ r, 0 < r → ClusterSize r) :
    Tendsto (fun n ↦ ordCompl[2] (rokickiConstant.convergent n).den) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have hf := finite_good_oddPart_le (fun _ hq ↦ grid_rate_of_shortIntervalClusters h hq)
    (by norm_num : (0 : ℝ) < 1) B
  have hc : Tendsto (fun n ↦ (rokickiConstant.convergent n : ℝ)) atTop (𝓝 rokickiConstant) := by
    simpa only [← Real.convs_eq_convergent] using of_convergence (v := rokickiConstant)
  have havoid := (hf.eventually_all (p := fun r n ↦ rokickiConstant.convergent n ≠ r)).2
    (fun r _ ↦ (hc.eventually_ne (irrational_rokickiConstant' ∘ fun he ↦ ⟨r, he.symm⟩)).mono
      (fun _ hn he ↦ hn (congrArg ((↑) : ℚ → ℝ) he)))
  filter_upwards [havoid] with n hn
  by_contra! hbad
  apply hn _ ⟨hbad.le, ?_⟩ rfl
  simpa [show -(1 + (1 : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg (rokickiConstant.convergent n).den : (0 : ℝ) ≤ _), one_div]
    using abs_sub_convergent_le irrational_rokickiConstant' n

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.tendsto_oddPart_convergent
