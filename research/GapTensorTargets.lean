/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ResidueRuns
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Testing the rank of arrays of consecutive discounted gap tails -/

namespace RokickiConstant.GapTensor

/-- The same indexing and discount as the prime gap tail, for an arbitrary gap sequence. -/
noncomputable def tail (g : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, (g (n + j) : ℝ) / 2 ^ (j + 1)

/-- One positive even gap stream with integral tails has, after centering and
scaling, literal identity matrices of every size in reversed-column tail windows. -/
def integralIdentityWindows : Prop :=
  ∃ g : ℕ → ℕ, (∀ n, 0 < g n ∧ Even (g n) ∧ g n ≤ 8) ∧
    (∀ n, tail g n = 4 ∨ tail g n = 6) ∧
    HasSum (fun n ↦ ((3 + ∑ i ∈ Finset.range n, g i : ℕ) : ℝ) / 2 ^ (n + 1)) 9 ∧
    ∀ d : ℕ, ∃ a : ℕ, (fun i j : Fin d ↦
      (tail g (a + i.val + (d - 1 - j.val)) - 4) / 2) = (1 : Matrix (Fin d) (Fin d) ℝ)

end RokickiConstant.GapTensor
