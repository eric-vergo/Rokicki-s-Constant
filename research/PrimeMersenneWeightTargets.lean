/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformTargets

/-! # The exact bias of the square-denominator orbit and a moving range -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

def mersenneWeightLaw : Prop :=
  ∀ H : ℕ, 2 ≤ H →
    let q := 2^H-1
    2*(∑ k ∈ range (H*q), rootGridDigit 1 (q^2) k) + (H-2) = H*q

/-- The absolute signed excess enters the lower bound directly. -/
def excessSwitchLaw : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, 0 < P → (P:ℝ) ≤ exp (κ*sqrt (log n)) → ∀ M D h B : ℕ,
      0 < M → 0 < D → 0 < h → h ≤ P → 0 < B → B ≤ 2^P → M*D ∣ 2^P-1 →
      ∀ u : ℤ, ¬ D ∣ u.natAbs → sameWeight P M D u →
      ∀ y : ℝ, (B:ℝ)*(2^h-1)*y = (M:ℝ)*(rokickiConstant - u/((M:ℝ)*D)) →
      let S := |(P:ℝ) - 2*↑(∑ k ∈ range P, rootGridDigit u (M*D) k)|
      ∀ a : ℕ, a ≤ 1 → S*n ≤ 24*(P:ℝ)^2*count y n n h a ∧
        S*n ≤ 72*(P:ℝ)^2*count y 0 n h a

def mersenneSwitchLaw : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ H p h : ℕ, 3 ≤ H → 0 < p → 0 < h →
      let q := 2^H-1
      let P := H*q
      let y := p*(rokickiConstant - 1/(q:ℝ)^2)
      (P:ℝ) ≤ exp (κ*sqrt (log n)) → p*(2^h-1) ∣ q → ∀ a : ℕ, a ≤ 1 →
        ((H:ℝ)-2)*n ≤ 24*(P:ℝ)^2 * count y n n h a ∧
        ((H:ℝ)-2)*n ≤ 72*(P:ℝ)^2 * count y 0 n h a

def balancedTwoLaw : Prop :=
  (∑ i ∈ range 6, rootGridDigit 1 9 i = 3) ∧
  ∀ p h : ℕ, 0 < p → 0 < h → p*(2^h-1) ∣ 3 → denseAt (p*(rokickiConstant - 1/9)) h

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
