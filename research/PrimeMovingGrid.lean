/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMovingGridScale
import research.PrimeMovingGridFinite

/-! # The product obstruction for moving multipliers of small order -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag.MovingGrid

theorem movingLaw_of_grid (h : Stammer.proportionalGridLaw) : movingLaw := by
  intro α hp hq ε hε
  let δ := margin ε
  have hd : 0 < δ := by unfold δ margin; positivity
  have hu : δ ≤ 1/16 := min_le_left _ _
  have hv : δ ≤ ε/32 := min_le_right _ _
  filter_upwards [grid_window h hp hq hd,period_size hq hd,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4/δ)]
      with J hg ht hJ A P b D hA hP hm hα hb hD h₁ h₂ a ha
  let S := ⌊δ*J⌋₊+1
  have h₀ : (4:ℝ) ≤ δ*J := by linarith only [(div_le_iff₀ hd).mp hJ]
  have hs : δ*J ≤ S := by
    unfold S
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hs' : (S:ℝ) ≤ δ*J+1 := by
    unfold S
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have hj : 10*S < J := by
    exact_mod_cast (show 10*(S:ℝ) < J by
      linarith only [h₀,hs',mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg J)])
  have hr : (2:ℝ)^(margin ε*J) ≤ 2^S := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  obtain ⟨hne,hz,hsum,hl⟩ := two_grids (by unfold S;omega : 0 < S) hj hD hb hA
    (ht A P hP hm hα) (h₁.trans (mul_le_mul_of_nonneg_left hr (by positivity))) (h₂.trans hr)
    (fun n hn hn' ↦ hg n A P hn hn' hA hP hm hα) ha
  refine ⟨hne,hz,?_⟩
  have hh : (D:ℝ)^ε = ((D:ℝ)^2)^(ε/2) := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (D:ℝ))]
    norm_num
    ring_nf
  rw [hh]
  refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow (by positivity) hl (by positivity : 0 ≤ ε/2))
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (2:ℝ)),← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have hb' : ((a.natAbs*D).factorization 2 : ℝ) < 5*S := by exact_mod_cast hsum
  have ht' : (J:ℝ) ≤ 2*((J-1-S:ℕ):ℝ) := by
    exact_mod_cast (show J ≤ 2*(J-1-S) by unfold S at *;omega)
  linarith only [hb',hs',h₀,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg J),
    mul_le_mul_of_nonneg_right ht' hε.le]

end RokickiConstant.MarkedMoments.Lag.MovingGrid

#print axioms RokickiConstant.MarkedMoments.Lag.MovingGrid.movingLaw_of_grid
