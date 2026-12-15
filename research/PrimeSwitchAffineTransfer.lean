/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAffineOrbit
import research.PrimeSwitchAffineScale

/-! # Multiplying a fixed lag by the orbit length and paying the bit buffer -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template

private theorem size_bound {M : ℤ} {P q : ℕ} (hM : M.natAbs ≤ q*2^P) :
    2^(P+1)*M.natAbs < 2^(2*P+q+1) := by
  have hq : q < 2^q := Nat.lt_two_pow_self
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ hM) ?_
  rw [show 2*P+q+1 = P+1+(q+P) by omega,pow_add _ (P+1),pow_add _ q]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hq (by positivity)) (by positivity)

theorem affineLaw_of_relation (hs : relationLaw) (ho : orbitLaw) : affineLaw := by
  obtain ⟨κ,hκ,hs⟩ := hs
  refine ⟨κ,hκ,?_⟩
  intro p r q m hp hq hm y A hA
  obtain ⟨K,s,t,hK,h⟩ := ho p r q m hp hq hm
  let W := s+2*K+q+2
  filter_upwards [hs (A+1) (by positivity),eventually_ge_atTop t,
    log_top.eventually_gt_atTop (W:ℝ)] with n hn ht hl j hj hL a ha
  obtain ⟨M,u,hrel,hM,hb⟩ := h j hj
  apply hn y M u s t (K*j) j (2*(K*j)+q+1) hrel hM (by positivity) hj ht (size_bound hb) _ a ha
  have hw : s+j+(2*(K*j)+q+1) ≤ j*W := by
    unfold W
    nlinarith
  have hl' : 0 < log n := lt_of_le_of_lt (Nat.cast_nonneg W) hl
  rw [Real.rpow_add hl',Real.rpow_one]
  refine le_trans (Nat.cast_le.mpr hw) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul hL hl.le (Nat.cast_nonneg W) (by positivity)

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.affineLaw_of_relation
