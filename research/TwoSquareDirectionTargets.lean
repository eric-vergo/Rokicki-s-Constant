/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.TwoSquareParityTargets

/-! # Direction of the discrepancy at even cutoffs -/

open Finset
namespace RokickiConstant.TwoSquare

/-- At slope one half, the excess of even terms is unbounded. -/
def parityDirectionLaw : Prop :=
  ∀ c C : ℝ, ∃ n : ℕ,
    let K := Nat.sumTwoSqCount (2*n)
    let D := (∑ k ∈ range K, ((Nat.sumTwoSq k % 2 : ℕ) : ℝ)) - c*K
    if c < 1/2 then C < D else D < -C

end RokickiConstant.TwoSquare
