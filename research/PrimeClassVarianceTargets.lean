/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Periodic

/-! # Second moment of a weighted window of centered divisibility tests -/

open Finset
namespace RokickiConstant.PrimeClass

noncomputable def atom (ℓ t : ℕ) : ℝ :=
  1/(ℓ:ℝ) - if ℓ ∣ t then 1 else 0

noncomputable def mass (S : Finset ℕ) : ℝ :=
  ∑ ℓ ∈ S, 1/(ℓ:ℝ)

noncomputable def test (w : ℕ → ℝ) (S : Finset ℕ) (H x : ℕ) : ℝ :=
  ∑ i ∈ range H, w (x+i) * ∑ ℓ ∈ S, atom ℓ (x+i)

/-- Rightward windows can extend past Z. Only the starting position is truncated. -/
def varianceLaw : Prop :=
  ∀ q R Z H : ℕ, 0 < q → ∀ S : Finset ℕ,
    (∀ ℓ ∈ S, ℓ.Prime ∧ q < ℓ ∧ H < ℓ ∧ ℓ ≤ R) →
    ∀ w : ℕ → ℝ, Function.Periodic w q → (∀ t, |w t| ≤ 1) →
      ∑ x ∈ range Z, test w S H x ^ 2 ≤
        2 * Z * H * mass S + 4 * (q:ℝ) * R^4 * H^2

end RokickiConstant.PrimeClass
