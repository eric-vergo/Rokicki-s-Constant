/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorTargets

/-! # The reciprocal physical kernel cannot detect normality -/

open Finset
namespace RokickiConstant.ReciprocalXor

/-- The length-one contribution with reciprocal physical weight. For a sign stream
`x`, use `v m i = x (m+i)`. The more general rows need not be translates. -/
noncomputable def first (p : ℕ → ℕ) (v : ℕ → ℕ → ℝ) (N L : ℕ) : ℝ :=
  (∑ n ∈ range N, ∑ m ∈ range n,
    ((∑ i ∈ range L, v m i * v n i) ^ 2) * L / (L + (p n - p m : ℕ) : ℝ)) /
      (4 * N * (L:ℝ)^2)

/-- For anchors under the prime guard, even the first length has a uniform
positive lower bound. No independence or randomness of the rows is required. -/
def reciprocalFloor : Prop :=
  ∀ (p : ℕ → ℕ) (v : ℕ → ℕ → ℝ) (N : ℕ), 2^15 ≤ N →
    let L := Nat.log 2 N + 1
    (∀ m < N, p m ≤ 32 * N * L) →
    (∀ m < N, ∀ i < L, v m i ^ 2 = 1) →
    1/4224 ≤ first p v N L

end RokickiConstant.ReciprocalXor
