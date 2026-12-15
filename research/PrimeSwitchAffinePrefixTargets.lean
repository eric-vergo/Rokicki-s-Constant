/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAffineTargets

/-! # Directed affine switches with both endpoints inside a prefix -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template

def affinePrefixLaw : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ p r : ℤ, ∀ q m : ℕ, p ≠ 0 → 0 < q → 0 < m →
    let y := (p:ℝ)/q*rokickiConstant + r/(m:ℝ)
    ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 0 < h → (h:ℝ) ≤ (log n)^A →
      ∀ a : ℕ, a ≤ 1 → exp (κ * sqrt (log n)) ≤ (count y 0 n h a : ℝ)

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
