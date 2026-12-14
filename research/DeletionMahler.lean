/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionAlgebraic
import research.DeletionExponent
import research.DeletionFormScale

/-! # Any dependence among the readings forces a Mahler U-number -/

open Filter Topology Real MvPolynomial
namespace RokickiConstant.SparseDeletion

theorem integralForm.mul_baseline {x : ℕ → ℝ}
    (hx : integralForm rokickiConstant (fun k ↦ pairSlot k + 1) x) :
    integralForm rokickiConstant (fun k ↦ pairSlot k + 1) (fun k ↦ x k * finiteValue k) := by
  have hu (k) : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (pairSlot k + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (pairSlot_rapid.1.id_le k))
  have hs := hx.dyadic_mul (y := fun k ↦ finiteValue k - 2^(k+1) * rokickiConstant)
    finite_grid (fun k ↦ by
      have hb := binaryTail_mem_Icc (finite_bit k) 0
      have hl := mul_nonneg (by positivity : (0 : ℝ) ≤ 2^(k+1)) rokickiConstant_mem_Icc.1
      have ht := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 2^(k+1))
        rokickiConstant_mem_Icc.2
      have ho : (1 : ℝ) ≤ 2^(pairSlot k+1) := one_le_pow₀ (by norm_num)
      unfold finiteValue
      exact abs_le.mpr ⟨by linarith [hb.1, hu k], by linarith [hb.2]⟩)
  have hp := hx.mul_input.dyadic_mul (y := fun k ↦ (2 : ℝ) ^ (k+1))
    (fun k ↦ ⟨2^(pairSlot k+1) * 2^(k+1), by push_cast; rfl⟩)
    (fun k ↦ by rw [abs_of_pos (by positivity)]; exact hu k)
  convert hs.add hp using 1
  funext k
  ring

theorem mahlerCriterion_proof : mahlerCriterion := by
  intro h
  refine ⟨dependenceCriterion_proof h, ?_⟩
  by_contra hu
  apply h
  refine selector_transfer follows follows_unused pathLaw_proof.2.2.1 ?_
  intro x y ht P hp
  have hf : integralForm rokickiConstant (fun k ↦ pairSlot k + 1)
      (fun n ↦ aeval (y n) P) := by
    clear hp
    induction P using MvPolynomial.induction_on with
    | C a => simp only [aeval_C]; exact integralForm.rat _ _ a
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, aeval_X]
      cases i with
      | none => exact hp.mul_baseline
      | some i =>
        exact hp.dyadic_mul (fun n ↦ trunc_grid (switched_bit (follows i)) (pairSlot n))
          (fun n ↦ (trunc_abs (switched_bit (follows i)) _).trans (one_le_pow₀ (by norm_num)))
  apply hf.vanish hu
  intro D
  simpa only [hp, sub_zero] using fast_eval ht D P

end RokickiConstant.SparseDeletion
