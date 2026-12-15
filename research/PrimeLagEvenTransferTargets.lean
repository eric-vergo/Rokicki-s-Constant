/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagEvenTargets
import research.PrimeLagFourth

/-! # Even-moment transfer to a single lag -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

def evenTransferLaw : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ n H d : ℕ, ∀ T : ℕ → ℝ, ∀ κ C : ℝ,
    0 < κ → 0 < C → 0 < H → 0 < n →
    ((oddPrime (2*n):ℝ) + H) * d^2 ≤ κ * H * n / 2 →
    κ * H * n ≤ projection n H T →
    weightedEven r n H T ≤ C * d^(2*r) * H * (n:ℝ) →
    min 1 ((κ/4)^(2*r) / C) * n ≤
      (d:ℝ)^((2*(r:ℝ))/(2*r-1)) * lagMatches n d

end RokickiConstant.MarkedMoments.Lag.Band
