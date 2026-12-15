/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWheelModelTargets

/-! # Mass and bounded shifts of the geometric two-gap reference -/

open Filter Finset
namespace RokickiConstant.GapCarry

theorem geometric_pair_eval (x : ℝ) (j b : ℕ) (hb : b < 2) :
    geometricPair x (6+4*j+2*b) =
      (1-(1-2/x))*(1-2/x)^b*((1-2/x)^j-(1-2/x)^(2*j+1)) := by
  have he : Even (6+4*j+2*b) := ⟨3+2*j+b,by omega⟩
  simp only [geometricPair, show 6 ≤ 6+4*j+2*b ∧ Even (6+4*j+2*b) from ⟨by omega,he⟩,
    show (6+4*j+2*b-6)/4=j by omega,show (6+4*j+2*b-6)/2%2=b by omega, and_self, ite_true]

private noncomputable def pairTail (r : ℝ) (j : ℕ) := (1+r)*r^j-r^(2*j+1)

private theorem pair_sum (x : ℝ) (j : ℕ) :
    ∑ b ∈ range 2, geometricPair x (6+4*j+2*b) =
      pairTail (1-2/x) j - pairTail (1-2/x) (j+1) := by
  rw [Finset.sum_range_succ  _ 1,sum_range_one,geometric_pair_eval _ _ 0 (by decide),
    geometric_pair_eval _ _ 1 (by decide)]
  unfold pairTail
  rw [show 2*(j+1)+1 = 2*j+1+2 by omega,pow_add _ (2*j+1),pow_succ _ j]
  ring

private theorem modelMass_eq (x : ℝ) (W K : ℕ) :
    modelMass x W K = 1 - pairTail (1-2/x) (K*W) := by
  let f k := pairTail (1-2/x) (k*W)
  have he (k : ℕ) (_ : k ∈ range K) :
      ∑ b ∈ range 2, modelBucket x W k b = f k - f (k+1) := by
    unfold modelBucket
    rw [sum_comm]
    have ht (j : ℕ) (_ : j ∈ range W) := pair_sum x (k*W+j)
    rw [sum_congr rfl ht]
    simp only [add_assoc]
    rw [sum_range_sub' (fun j ↦ pairTail (1-2/x) (k*W+j))]
    simp [f,add_mul]
  unfold modelMass
  rw [sum_congr rfl he,sum_range_sub']
  simp [f,pairTail]

theorem modelMass_limit {x : ℝ} (hx : 2 < x) {W : ℕ} (hw : 0 < W) :
    Tendsto (modelMass x W) atTop (nhds 1) := by
  let r := 1-2/x
  have hx₀ : 0 < x := by linarith
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hx₀).mpr (by linarith))
  have hr' : r < 1 := sub_lt_self _ (by positivity)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
  have ht : Tendsto (fun K : ℕ ↦ K*W) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hw) tendsto_id
  have hu : Tendsto (fun K : ℕ ↦ 2*(K*W)+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n*W ≤ 2*(n*W)+1 by omega) ht
  simp_rw [show modelMass x W = (fun K ↦ 1-pairTail r (K*W)) from
    funext fun K ↦ modelMass_eq x W K]
  simpa only [mul_zero,sub_zero,pairTail,Function.comp_apply] using
    ((((hp.comp ht).const_mul (1+r)).sub (hp.comp hu)).const_sub 1)

theorem geometric_shift {x : ℝ} (hx : 2 < x) (j b s : ℕ) (hb : b < 2) :
    (1-2/x)^s * geometricPair x (6+4*j+2*b) ≤ geometricPair x (6+4*(j+s)+2*b) := by
  rw [geometric_pair_eval _ _ _ hb,geometric_pair_eval _ _ _ hb,mul_left_comm]
  have hx₀ : 0 < x := by linarith
  have hr : 0 ≤ 1-2/x := sub_nonneg.mpr ((div_le_iff₀ hx₀).mpr (by linarith))
  have hr' : 1-2/x ≤ 1 := sub_le_self _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr hr') (by positivity))
  rw [mul_sub,← pow_add,← pow_add,add_comm s j]
  exact sub_le_sub_left (pow_le_pow_of_le_one hr hr' (by omega)) _

end RokickiConstant.GapCarry
