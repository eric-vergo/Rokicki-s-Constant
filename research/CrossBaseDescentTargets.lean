/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeTargets

/-! # A common fixed reading for every rational grid period -/

namespace RokickiConstant.CrossBase

/-- A fixed reading and a chain pointing to zero in the same rational phase.
The signed differences from the fixed reading halve their period parameter
at each step. No parity condition is imposed on the original period. -/
def fixedDescent : Prop :=
  ∀ (d : ℕ → ℕ) (P t : ℕ) (s : ℤ) (r : ℚ), 0 < P → (s = 1 ∨ s = -1) →
    (∀ j, d j ≤ 1) → (∀ N, ∃ n, ∀ j < N, d (n + j) = 0) →
    (∀ N, ∃ n, ∀ j < N, d (n + j) = 1) →
    (∃ A : ℤ, (2 : ℝ) ^ t * (4 ^ P - 1) * r = A) →
    3 * binaryTail d 0 = r + s * expansionTail 4 d 0 →
    ∃ (v : ℕ → ℕ) (x : ℕ → ℕ → ℕ),
      (∀ j, v j ≤ 1) ∧ Function.Periodic v P ∧ binaryTail v 0 ∈ Set.Ioo 0 1 ∧
      (∀ j, x 0 j = 0) ∧
      (∀ i, (∀ j, x (i + 1) j ≤ 1) ∧ Function.Periodic (x (i + 1)) P ∧
        binaryTail (x (i + 1)) 0 ∈ Set.Ioo 0 1 ∧
        IntCongr (3 * (binaryTail v 0 - binaryTail (x i) 0))
          (s * (expansionTail 4 v 0 - expansionTail 4 (x (i + 1)) 0))) ∧
      (∀ i L : ℕ, P = 2 ^ i * L → Function.Periodic (fun j ↦ (v j : ℤ) - x i j) L) ∧
      (∀ i L : ℕ, P = 2 ^ i * L → Odd L → binaryTail (x i) 0 = binaryTail v 0) ∧
      (binaryTail (x 1) 0 = binaryTail v 0 → ∃ B : ℤ, (2 : ℝ) ^ t * 15 * r = B)

end RokickiConstant.CrossBase
