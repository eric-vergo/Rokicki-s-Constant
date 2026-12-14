/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.UnbalancedDenominator
import research.external.StammerDiscrepancy

/-! # Unconditional odd-part growth for unbalanced prime-digit approximations -/

open Filter Real
namespace RokickiConstant.Stammer

/-- The unconditional fixed-modulus Siegel–Walfisz estimate gives growing
odd parts for all quadratic approximations of nonzero repetend excess. -/
theorem unbalancedGridEscape_proof : unbalancedGridEscape :=
  unbalancedGridEscape_of_period macroscopicPeriodLaw_proof

/-- Direct reduced-denominator statement on the actual prime series. -/
theorem unbalancedDenominator_proof :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, ∀ a : ℤ,
      D.Coprime a.natAbs → unbalancedReducedOrbit a D →
      |rokickiConstant - (a:ℝ)/D| < 1/(D:ℝ)^2 →
      exp (c * sqrt (log (log D))) ≤ (ordCompl[2] D : ℕ) :=
  unbalancedDenominator_of_escape unbalancedGridEscape_proof

/-- Actual ordinary convergents, with the signed digits of their reduced rational
value determining whether the unbalanced-orbit condition holds. -/
theorem unbalancedConvergents_proof :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, ∀ i : ℕ,
      let r := rokickiConstant.convergent i
      r.den = D → unbalancedReducedOrbit r.num D →
      exp (c * sqrt (log (log D))) ≤ (ordCompl[2] D : ℕ) :=
  unbalancedConvergents_of_escape unbalancedGridEscape_proof

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.unbalancedDenominator_proof
#print axioms RokickiConstant.Stammer.unbalancedConvergents_proof
