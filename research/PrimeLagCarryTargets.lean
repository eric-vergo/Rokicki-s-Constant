/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagEvenTargets
import RokickiConstant.General.Decoding

/-! # Binary digit counts after adding two shifts of the prime reading -/

open Finset Filter Real
namespace RokickiConstant.MarkedMoments.Lag.Add

/-- Zero-based fractional bit, using the terminating expansion at dyadic points. -/
noncomputable def bit (y : ℝ) (i : ℕ) : ℕ := (⌊(2:ℝ)^(i+1) * y⌋ % 2).toNat

noncomputable def occurrences (y : ℝ) (n a : ℕ) : ℕ :=
  #{i ∈ Ico n (2*n) | bit y i = a}

/-- A later occurrence of both digits protects the count against rounding. -/
def finiteLaw : Prop :=
  ∀ n d : ℕ, (∀ a : ℕ, a ≤ 1 → ∃ i ∈ Ico (2*n) (4*n), rokickiDigit i = a) →
    ∀ y : ℝ, |y - (2^d + 1) * rokickiConstant| ≤ 1 / 2^(4*n) →
      ∀ a : ℕ, a ≤ 1 → lagCount n d a ≤ occurrences y n a + 1

/-- Neither digit can be sparse in any such approximation, uniformly up to log powers. -/
def digitLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      ∀ y : ℝ, |y - (2^d + 1) * rokickiConstant| ≤ 1 / 2^(4*n) →
        ∀ a : ℕ, a ≤ 1 → c * n ≤ (d:ℝ)^(1+ε) * occurrences y n a

end RokickiConstant.MarkedMoments.Lag.Add
