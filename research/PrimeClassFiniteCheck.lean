/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassVariance
import research.PrimeClassEnergy
import Mathlib.Tactic.NormNum

/-! # Controls for nonconstant weights and signed rank windows -/

open Finset
namespace RokickiConstant.PrimeClass.Control

open MarkedMoments.Lag

private noncomputable def w (x : ℕ) : ℝ := if x % 2 = 0 then 1 else -1

example : Function.Periodic w 2 ∧ (∀ x, |w x| ≤ 1) ∧
    (∀ ℓ ∈ ({3,5} : Finset ℕ), ℓ.Prime ∧ 2 < ℓ ∧ 2 < ℓ ∧ ℓ ≤ 5) := by
  refine ⟨fun x ↦ ?_,fun x ↦ ?_,?_⟩
  · simp [w]
  · unfold w
    split <;> norm_num
  · decide

example : mass {3,5} = 8/15 := by
  norm_num [mass]

set_option maxHeartbeats 800000 in
example : ∑ x ∈ range 30, test w {3,5} 2 x ^ 2 = 32 := by
  simp only [test,sum_insert (by decide : (3:ℕ) ∉ ({5} : Finset ℕ)),sum_singleton]
  norm_num [sum_range_succ,w,atom]

private def p (k : ℕ) : ℕ := 2*k+1

private def z (k : ℕ) : Fin 2 := if k = 3 then 1 else 0

example : StrictMono p ∧ 3 ≤ p 2 ∧ Binary.budget z 2 0 (fun _ ↦ 1) := by
  refine ⟨fun {i j} h ↦ by unfold p; omega,by decide,fun i ↦ by norm_num,?_⟩
  intro a b _ _ _
  apply (abs_sum_le_sum_abs _ _).trans
  have he (i : ℕ) : |Binary.sign z i| = 1 := by
    unfold Binary.sign
    split <;> norm_num
  simp [he]

private theorem shell : Ico 2 (2*2) = ({2,3} : Finset ℕ) := by decide

example : ∑ x ∈ range (p (2*2)), race p z 2 3 x ^ 2 = 4 := by
  rw [show p (2*2) = 9 by decide]
  simp only [race,shell,mem_Ico,p,Binary.sign,z]
  norm_num [sum_range_succ]

example : ∑ x ∈ range (p (2*2)), race p z 2 3 x * (x:ℝ) = -6 := by
  rw [show p (2*2) = 9 by decide]
  simp only [race,shell,mem_Ico,p,Binary.sign,z]
  norm_num [sum_range_succ]

example : ∑ i ∈ range 3, ∑ k ∈ Ico 2 (2*2),
    Binary.sign z k * ((p k-i:ℕ):ℝ) = -6 := by
  simp only [shell,p,Binary.sign,z]
  norm_num [sum_range_succ]

/-- Without a left endpoint guard, truncated subtraction repeats the origin zero. -/
example : ∑ x ∈ range 2, race id (fun _ ↦ 0) 1 3 x * 1 ≠
    ∑ i ∈ range 3, ∑ k ∈ Ico 1 (2*1), Binary.sign (fun _ ↦ 0) k *
      (fun _ : ℕ ↦ (1:ℝ)) (id k-i) := by
  simp only [race,show Ico 1 (2*1) = ({1} : Finset ℕ) by decide,sum_singleton,mem_Ico,id,Binary.sign,sum_range_succ,range_zero,sum_empty]
  norm_num [sum_range_succ]

end RokickiConstant.PrimeClass.Control
