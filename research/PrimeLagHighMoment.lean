/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighFiber
import research.PrimeLagHighMultiplicity

/-! # Full even moment over a uniform unit residue -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

private theorem shape_size {Y H D : ℝ} (hy : 0 ≤ Y) (hh : 0 ≤ H) (hd : 0 ≤ D)
    (r m : ℕ) :
    Y^(2*r-m) * (if m ≤ r then H^m else H^r * D) ≤
      (1+Y)^r * (H+(1+Y))^r + H^r * (1+Y)^(r-1) * D := by
  have hu : 1 ≤ 1+Y := le_add_of_nonneg_right hy
  have hv : Y ≤ 1+Y := le_add_of_nonneg_left zero_le_one
  split
  · rename_i hm
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [show 2*r-m = r+(r-m) by omega,pow_add,mul_assoc]
    refine mul_le_mul (pow_le_pow_left₀ hy hv _) ?_ (by positivity) (by positivity)
    have h₁ : Y ≤ H+(1+Y) := by linarith
    have h₂ : H ≤ H+(1+Y) := by linarith
    refine le_trans (b := (H+(1+Y))^(r-m) * (H+(1+Y))^m) (by gcongr) ?_
    rw [← pow_add,Nat.sub_add_cancel hm]
  rename_i hm
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [← mul_assoc,mul_comm _ (H^r)]
  have hs := (pow_le_pow_left₀ hy hv (2*r-m)).trans
    (pow_le_pow_right₀ hu (by omega : 2*r-m ≤ r-1))
  gcongr

theorem completeMoment_proof (r : ℕ) : completeMoment r := by
  obtain ⟨C,hC,K,h⟩ := multiplicityBound_proof r
  let T := Fin (2*r) → Fin (2*r) → Bool
  have ht : 0 < Fintype.card T := Fintype.card_pos
  refine ⟨Fintype.card T * C,by positivity,K,fun y H hy hh ↦ ?_⟩
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hd : 0 ≤ log H := log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
  let f (a : Fin (2*r) → ℕ) := (∏ i, turnRe (a i)) * anchorMean y a
  let S := assignments (2*r) H
  let U := (1+log y)^r * (H+(1+log y))^r + (H:ℝ)^r * (1+log y)^(r-1) * (log H)^K
  have hu : 0 ≤ U := by unfold U; positivity
  have hb (b) (hb : b ∈ S.image shape) :
      |∑ a ∈ S.filter (fun a ↦ shape a = b), f a| ≤ C*U := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hb
    obtain ⟨m,σ,hσ,he⟩ := sum_one_shape y H z
    unfold f S
    rw [he]
    refine (h _ _ hy hh _ σ hσ).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (shape_size hl (Nat.cast_nonneg _) (pow_nonneg hd _) r m) hC.le
  change |∑ a ∈ S, f a| ≤ _
  rw [← sum_fiberwise_of_maps_to (g := shape) (t := S.image shape)
    (fun i hi ↦ mem_image_of_mem _ hi)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const,nsmul_eq_mul, mul_assoc (Fintype.card T:ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (mul_nonneg hC.le hu)

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.completeMoment_proof
