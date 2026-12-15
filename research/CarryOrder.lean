/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.CarryOrderTargets
import research.CarryResidual
import research.SignedBlock

/-! # Clearing a rational slope and applying the prime order obstruction -/

open Filter Real
namespace RokickiConstant.MixedPower

theorem affineResidualLaw_proof : affineResidualLaw := by
  rintro b u v w z L M A B hl ⟨hb,hu,hv,hw,hM,_,hr,he⟩
  obtain ⟨a,ha⟩ := carry_residual hb hl hu hv hw he
  let D := carryDelta b u v w z
  have hd : 0 < D := by
    have := (carry_multiplier hb hu hv hw).1
    have : 0 < b^z := by positivity
    unfold D carryDelta
    omega
  refine ⟨Nat.mul_pos hM hd, B*a-D*A, ?_⟩
  change |↑(M*D) * rokickiConstant - ↑(B*a-D*A)| ≤ _
  change |(D:ℝ) * rokickiConstantBase b - a| ≤ _ at ha
  push_cast
  rw [show (M:ℝ) * D * rokickiConstant - (B*a-D*A) =
    B * (D * rokickiConstantBase b - a) by linear_combination - (D:ℝ) * hr, abs_mul]
  exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans_eq (by ring)

theorem affineOrder_of_grid (hg : Stammer.proportionalGridLaw) : affineOrderLaw := by
  intro C
  obtain ⟨K,hK,he⟩ := grid_lower hg (C*31)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (16*(N+1))] with L hL
  intro b u v w z M A B hh hB s q P hs hq hp hP hd p
  by_contra! hlt
  let m := L/16
  have hs' : s ≤ C*31*m := by
    rw [mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left C (by unfold m; omega))
  obtain ⟨a,ha⟩ := (affineResidualLaw_proof b u v w z L M A B (by omega) hh).2
  rw [hd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ha
  have hlow := hN m (by unfold m; omega) s q P hs' hq hp hP hlt a
  have hb : (2:ℝ) ≤ b := by exact_mod_cast hh.1
  have hupp : (2:ℝ)^(2*m) * |(B:ℝ)| ≤ (b:ℝ)^(L/4) := by
    apply (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (2:ℝ)^(2*m))).trans
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 2*m + L/16 ≤ L/4 by unfold m; omega)).trans
      (pow_le_pow_left₀ (by norm_num) hb _)
  apply hlow.not_ge
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_one (by positivity)]
  exact hupp

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.affineResidualLaw_proof
#print axioms RokickiConstant.MixedPower.affineOrder_of_grid
