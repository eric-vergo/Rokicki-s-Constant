/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagLinearTargets

/-! # Odd residuals after removing the anchor prime -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

noncomputable def offCenter (n H t p : ℕ) : ℝ :=
  scale n * (side 2 n (H-t-1) false p + side 2 n t true p)

noncomputable def offTail (n H : ℕ) (u : ℝ) : ℝ :=
  ∑ t ∈ range H, ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)),
    (offCenter n H t p - trim u (offCenter n H t p))

def centerErrorLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, H ≤ oddPrime n → ∀ u : ℝ, C ≤ u →
    let T := windowTest n H (level 2 n) 20
    u^4 * (residual n H T u - offTail n H u) ≤ C * weightedEven 2 n H T

/-- The signed excess outside a symmetric interval, summed over nonzero shifts. -/
def offTailLaw : Prop :=
  ∀ K₀ : ℝ, ∃ K : ℝ, K₀ ≤ K ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      let H := ⌈(225792:ℝ)*d^2*log n⌉₊
      offTail n H (K*d) ≤ (1/16128) * H * n / 16

end RokickiConstant.MarkedMoments.Lag.Band.High
