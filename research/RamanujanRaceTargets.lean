/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.TwistedDivisorTargets
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree

/-! # Ramanujan main term for the short prime race -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

/-- The divisor formula for a Ramanujan sum, including zero shift. -/
noncomputable def ramanujan (r h : ℕ) : ℝ :=
  ∑ d ∈ r.divisors, if d ∣ h then (d : ℝ) * μ (r / d) else 0

/-- In the ordinary case take B = 1. In the wider-window test B may be
a prime excluded by the modified Bombieri–Vinogradov estimate. -/
def testModuli (R B : ℕ) : Finset ℕ :=
  (Icc 1 R).filter fun r ↦ Nat.Coprime r B

/-- Common main term of the normalized mixed and squared correlations. -/
noncomputable def ramanujanMain (R B h : ℕ) : ℝ :=
  ∑ r ∈ testModuli R B, ((μ r : ℝ) ^ 2 / r.totient ^ 2) * ramanujan r h

/-- Coefficient of the divisibility indicator at d. -/
noncomputable def ramanujanWeight (R B d : ℕ) : ℝ :=
  ∑ r ∈ testModuli R B, if d ∣ r then
    ((μ r : ℝ) ^ 2 / r.totient ^ 2) * (d * (μ (r / d) : ℝ)) else 0

/-- Signed positive shifts of the actual Ramanujan expansion, with exact
triangular multiplicities. -/
noncomputable def ramanujanTriangle (R B H : ℕ) : ℝ :=
  ∑ j ∈ range H, ((H - 2 * (j + 1) : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1) *
    ramanujanMain R B (2 * (j + 1))

/-- No analytic estimate is used in this reduction. -/
def ramanujanRaceLaw : Prop :=
  ∀ R B H,
    ramanujanMain R B 0 = ∑ r ∈ testModuli R B, (μ r : ℝ) ^ 2 / r.totient ∧
    (∀ h, 0 < h → ramanujanMain R B h = ∑ d ∈ h.divisors, ramanujanWeight R B d) ∧
    |ramanujanTriangle R B H| ≤ H * ∑ k ∈ range H, |foldedWeight (ramanujanWeight R B) k| ∧
    ramanujanMain R B 0 + 2 * ramanujanTriangle R B H / H =
      twistedModel H (ramanujanMain R B 0) (foldedWeight (ramanujanWeight R B))

end RokickiConstant.MarkedMoments
