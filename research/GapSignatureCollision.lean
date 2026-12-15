/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapSignaturePhase
import research.GapCollisionEdit
import research.GapMovingPhase

/-! # The preceding signature is a coarsening of the integer terminal tail -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

theorem pastCode_collision {N L : ℕ} {f : ℕ → ℕ} (hf : pastCode N L f) (r : ℕ) :
    let I := (Ico N (2*N)).filter fun i ↦ i % collisionPeriod N = r
    classCollision I f ≤ classCollision I (pastLabel L) := by
  intro I
  rw [collision_pair_count,collision_pair_count]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i hi ↦ ?_) (by positivity)
  obtain ⟨hi,hri⟩ := mem_filter.mp hi
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  obtain ⟨hj',hrj⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,hf j hj' i hi (hrj.trans hri.symm) he⟩

theorem pastCollisionCriterion_proof : pastCollisionCriterion := by
  intro h
  by_contra hq
  apply hq
  apply movingCollisionCriterion_proof
  intro ε he
  refine ((h ε he).and_eventually ((pastLabelLaw_proof hq).and (eventually_ge_atTop 1))).mono ?_
  rintro N ⟨⟨L,hL,hh⟩,hp,hn⟩
  have hc : pastCode N L (fun i ↦ ⌊gapTail i⌋₊) := by
    intro i hi j hj hm he
    exact hp L hL i (mem_Ico.mp hi).1 j (mem_Ico.mp hj).1 hm (congrArg (· / 2) he)
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sum_le_sum (fun r _ ↦ pastCode_collision hc r))
      (Nat.cast_nonneg N)) (log_nonneg (by exact_mod_cast hn))

end RokickiConstant.GapCarry
