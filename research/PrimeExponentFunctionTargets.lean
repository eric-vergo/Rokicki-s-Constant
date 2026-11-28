/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErdosPrimeSeries

/-! # Evaluating the generating function with primes as exponents -/

open Filter
open scoped Topology

namespace RokickiConstant.ErdosPrimeSeries

/-- The prime-exponent generating function with first term `z ^ 2 / 2`. -/
noncomputable def primeExponentFunction (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ Nat.nth Nat.Prime n / 2 ^ (n + 1)

/-- At the imaginary unit, the odd-prime contribution records the original constant. -/
def PrimeExponentAtI : Prop :=
  primeExponentFunction Complex.I = -1 / 2 + Complex.I * (1 / 2 - Real.rokickiConstant)

/-- The derivative along real radii tending up to 1 equals the Erdős prime series. -/
def PrimeExponentRadialDerivative : Prop :=
  Tendsto (fun r : ℝ ↦ (primeExponentFunction 1 - primeExponentFunction r) / (1 - r))
    (𝓝[<] 1) (𝓝 (primeSeries : ℂ))

end RokickiConstant.ErdosPrimeSeries
