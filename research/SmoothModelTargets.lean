/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothPackingTargets

/-! # Lacunary models for the order of the counting bound -/

open Finset
namespace RokickiConstant.MixedPower

/-- The binary number with ones at positions m^j, indexed from position one. -/
noncomputable def sparseValue (m : ℕ) : ℝ :=
  ⨆ n : ℕ, ∑ j ∈ range (n+1), 1 / (2:ℝ)^(m^j)

/-- The same irrational example works for every finite set of primes.
The first n+1 partial sums give n+1 distinct hits at height 2^(m^n). -/
def smoothModelLaw : Prop :=
  ∀ (η : ℝ), 0 < η → ∀ m : ℕ, η + 3 ≤ m →
    Irrational (sparseValue m) ∧ ∀ n : ℕ, ∃ F : Finset (ℕ × ℕ),
      F.card = n+1 ∧ ∀ w ∈ F, primitivePair w.1 w.2 ∧ w.2 ≤ 2^(m^n) ∧
        ∀ S : Finset ℕ, smoothResidual S (sparseValue m) w.1 w.2 ≤ 1/(w.2:ℝ)^η

end RokickiConstant.MixedPower
