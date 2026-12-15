/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandMomentTargets

/-! # Ordered shifts, including repeated slots -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem joint_perm {a b : Fin 4 → ℕ} (y : ℕ)
    (h : ∀ f : ℕ → ℝ, f (a 0) * f (a 1) * f (a 2) * f (a 3) =
        f (b 0) * f (b 1) * f (b 2) * f (b 3)) :
    jointMean y id a = jointMean y id b := by
  unfold jointMean unitMean
  refine prod_congr rfl fun j _ ↦ congrArg (· / _) (sum_congr rfl fun u _ ↦ ?_)
  simp only [Fin.prod_univ_four,id_eq,mul_assoc] at *
  exact h (fun x ↦ truncated (primes y j) (20+j) (u+x))

theorem anchor_symm (y : ℕ) : Symmetric (signedAnchor y) := by
  unfold Symmetric signedAnchor
  refine ⟨fun x t z v ↦ ?_,fun x t z v ↦ ?_,fun x t z v ↦ ?_⟩ <;>
    apply congrArg₂ (· * ·)
  · ring
  · apply joint_perm; intro f
    change f x * f t * f z * f v = f t * f x * f z * f v
    ring
  · ring
  · apply joint_perm; intro f
    change f x * f t * f z * f v = f x * f z * f t * f v
    ring
  · ring
  apply joint_perm; intro f
  change f x * f t * f z * f v = f x * f t * f v * f z
  ring

theorem joint_with {m : ℕ} {a : Fin m → ℕ} {σ : Fin 4 → Fin m}
    {b : Fin 4 → ℕ} (y : ℕ) (h : ∀ i, b i = a (σ i)) :
    jointMean y id b = jointMean y σ a := by
  have hb : b = a ∘ σ := funext h
  rw [hb]
  rfl

theorem anchor_abs (y x t z v : ℕ) :
    |signedAnchor y x t z v| ≤ |jointMean y id ![x,t,z,v]| := by
  have h (i j : ℕ) : |turnRe i| * |turnRe j| ≤ 1 :=
    (mul_le_mul (turn_abs_le i) (turn_abs_le j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [signedAnchor,abs_mul,abs_mul,abs_mul,abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rw [mul_assoc (|turnRe x| * |turnRe t|)]
  exact (mul_le_mul (h _ _) (h _ _) (by positivity) zero_le_one).trans_eq (one_mul _)

end RokickiConstant.MarkedMoments.Lag.Band
