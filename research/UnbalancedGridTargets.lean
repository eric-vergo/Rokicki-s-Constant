/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RootGridGrowthTargets

/-! # Unconditional growing odd-part targets for unbalanced rational orbits -/

open Filter Real

namespace RokickiConstant.Stammer

/-- A nonzero excess in the repeating part of a reduced approximation forces
its odd part above an exponential in the square root of the log of the bit depth. -/
def unbalancedGridEscape : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∀ (a : ℤ) (n q P : ℕ),
    1 < q → q.Coprime 2 → q.Coprime a.natAbs → Nat.log 2 (2^n*q) = L →
    0 < P → P ≤ q → 2^P ≡ 1 [MOD q] → gridExcess a q P ≠ 0 →
    |rokickiConstant - (a:ℝ)/((2:ℝ)^n*q)| < 1/((2:ℝ)^n*q)^2 →
    exp (c * sqrt (log L)) ≤ q

end RokickiConstant.Stammer
