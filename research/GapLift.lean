/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapPackTargets

/-! # Packing binary lifts into an integral translation -/

open Finset
namespace RokickiConstant.GapModel

def code (k : ℕ) (d : ℕ → ℕ) : ℕ := ∑ i ∈ range k, d i * 2^(k-1-i)

theorem code_const (k a : ℕ) : code k (fun _ ↦ a) = a * (2^k - 1) := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    unfold code at ih ⊢
    rw [sum_range_succ_mul_two_pow, ih, pow_succ]
    have hp : 0 < 2^k := by positivity
    rw [show 2^k * 2 - 1 = 2 * (2^k - 1) + 1 by omega]
    ring

theorem code_le {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) (k : ℕ) : code k d ≤ 2^k - 1 := by
  have h : code k d ≤ code k (fun _ ↦ 1) :=
    sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hd i)
  simpa only [code_const, one_mul] using h

theorem code_mul (d : ℕ → ℕ) (k Λ : ℕ) :
    code k (fun i ↦ Λ*d i) = Λ * code k d := by
  simp only [code, mul_sum, mul_assoc]

theorem commonLiftLaw_proof : commonLiftLaw := by
  intro μ Λ k d _ hd hb
  obtain ⟨a, rfl⟩ := hd
  refine ⟨μ * (a * code k d), dvd_mul_right .., ?_, ?_⟩
  · rw [show μ * (2^k-1) * a = μ * (a * (2^k-1)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (code_le hb k))
  · change code k (fun _ ↦ μ * (a * code k d)) = code k (fun i ↦ μ * (2^k-1) * a * d i)
    rw [code_const, code_mul]
    ring

end RokickiConstant.GapModel
