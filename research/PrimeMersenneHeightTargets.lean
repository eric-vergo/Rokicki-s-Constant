/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMersenneWeightTargets

/-! # A single positive bound through a moving range of block lengths -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

def mersenneHeightLaw : Prop :=
  ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ H p h : ℕ, 2 ≤ H → (H:ℝ) ≤ κ*sqrt (log n) → 0 < p → 0 < h →
      let q := 2^H-1
      let P := H*q
      let y := p*(rokickiConstant - 1/(q:ℝ)^2)
      p*(2^h-1) ∣ q → ∀ a : ℕ, a ≤ 1 →
        c*H*n ≤ (P:ℝ)^2 * count y n n h a ∧ c*H*n ≤ (P:ℝ)^2 * count y 0 n h a

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
