/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformTargets

/-! # Exact square loss for common nonzero sign means -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

def biasedLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, 0 < P → (P:ℝ) ≤ (log n)^A → ∀ M D h B : ℕ,
      0 < M → 0 < D → 0 < h → h ≤ P → 0 < B → B ≤ 2^P → M*D ∣ 2^P-1 →
      ∀ u : ℤ, ¬ D ∣ u.natAbs → sameWeight P M D u →
      2*(∑ k ∈ range P, rootGridDigit u (M*D) k) ≠ P →
      ∀ y : ℝ, (B:ℝ)*(2^h-1)*y = (M:ℝ)*(rokickiConstant - u/((M:ℝ)*D)) →
      ∀ a : ℕ, a ≤ 1 → c*n ≤ (P:ℝ)^2 * count y n n h a

def sevenWeightLaw : Prop :=
  sameWeight 21 7 7 1 ∧ ∑ k ∈ range 21, rootGridDigit 1 49 k = 10

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
