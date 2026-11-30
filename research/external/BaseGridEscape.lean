/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.BaseGridDenominators
import research.PrimePowerGridEscape
import research.external.DyadicGridEscape

/-! # Closed denominator results for integer-base readings of the original prime digits -/

open Filter Real Topology
namespace RokickiConstant.Stammer

/-- The original prime digits, read in any integer base, eventually avoid all
quadratic-scale intervals centered on a fixed base-power grid. -/
theorem baseGridQuadraticLaw_proof {B : ℕ} (hb : 2≤B) : baseGridQuadraticLaw B :=
  baseGridQuadraticLaw_of_deficit hb dyadicPrimeRunLaw_proof tendsto_dyadicPrimeDeficit_atTop

/-- For base p^h, the factor coprime to p of the reduced convergent denominators diverges. -/
theorem primePowerConvergentEscape_proof {p h : ℕ} (hp : p.Prime) (hh : 0<h) :
    primePowerConvergentEscape p h :=
  primePowerConvergentEscape_of_grid hp hh (baseGridQuadraticLaw_proof
    ((show 2 ≤ p from hp.two_le).trans (Nat.le_self_pow (by omega) p)))

/-- Exact unconditional upper bound for the square of a quadratic-quality denominator
embedded at depth n in a fixed grid, including composite bases. -/
theorem eventually_den_sq_le_prime_count_exponent {B q : ℕ} (hb : 2≤B) (hq : 0<q) :
    ∀ᶠ n : ℕ in atTop, ∀ {D : ℕ}, 0<D → D ∣ q*B^n → ∀ a : ℤ,
      |rokickiConstantBase B-(a:ℝ)/D| ≤ 1/(D:ℝ)^2 →
      (D:ℝ)^2 ≤ ((B:ℝ)-1)*(B:ℝ)^((2*oddPrime n).primeCounting) :=
  eventually_den_sq_le_base_pow_primeCounting dyadicPrimeRunLaw_proof hb hq

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.baseGridQuadraticLaw_proof
#print axioms RokickiConstant.Stammer.primePowerConvergentEscape_proof
#print axioms RokickiConstant.Stammer.eventually_den_sq_le_prime_count_exponent
