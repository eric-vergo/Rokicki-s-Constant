/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.ProportionalGrid
import research.PrimeMovingGrid
import research.PrimeMovingGridSeparation

/-! # Unconditional moving-grid product test and a separated family -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag.MovingGrid

theorem movingLaw_proof : movingLaw :=
  movingLaw_of_grid Stammer.proportionalGridLaw_proof

theorem tripleLaw_proof : tripleLaw := by
  intro ε hε
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/7 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [movingLaw_proof (1/7) (by norm_num) (by norm_num) ε hε,
    ht.eventually_ge_atTop 2,eventually_ge_atTop 8] with J hj hp hJ D
  have hd : D+1 = 3*2^J := Nat.sub_add_cancel (by
    have : (0:ℕ) < 2^J := by positivity
    omega)
  obtain ⟨h₁,h₂⟩ := triple_escape hd hJ
  refine ⟨h₁,h₂,?_⟩
  intro a ha
  have hD : 0 < D := by
    have : (0:ℕ) < 2^J := by positivity
    omega
  have hg : 1 ≤ (2:ℝ)^(margin ε*J) := one_le_rpow (by norm_num) (by unfold margin;positivity)
  have hv : (1:ℝ) ≤ D * (2:ℝ)^(margin ε*J) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD) hg
  have he : (D:ℝ) + 1 = 3*2^J := by exact_mod_cast hd
  refine (hj 3 2 1 D (by decide) (by decide) (by decide) (by simpa using hp)
    (by decide) hD (by simpa using hv) ?_ a ha).2
  norm_num
  rw [show (D:ℝ)-3*2^J = -1 by linarith only [he],abs_neg,abs_one]
  exact hg

end RokickiConstant.MarkedMoments.Lag.MovingGrid

#print axioms RokickiConstant.MarkedMoments.Lag.MovingGrid.movingLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.MovingGrid.tripleLaw_proof
