/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.RaceCorrelation

/-! # Product of two Ramanujan tests averaged over a reduced residue -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag

/-- For offsets x and y use a=|x|, b=|y|, h=|x−y|. -/
def compatible (a b h : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p ∣ h → (p ∣ a ↔ p ∣ b)) ∧ (p ∣ a → p ∣ b → p ∣ h)

/-- Density at a prime anchor for two compatible divisibility tests. -/
noncomputable def jointDensity (a b h d e : ℕ) : ℝ :=
  if d.Coprime a ∧ e.Coprime b ∧ d.gcd e ∣ h then 1 / ((d.lcm e).totient:ℝ) else 0

/-- Prime-anchor main term of the two normalized divisor expansions. -/
noncomputable def unitProduct (a b h r s : ℕ) : ℝ :=
  (∑ d ∈ r.divisors, ∑ e ∈ s.divisors,
    ((μ d:ℝ) * d) * ((μ e:ℝ) * e) * jointDensity a b h d e) / r.totient / s.totient

/-- Normalized Ramanujan sum. -/
noncomputable def atom (q a : ℕ) : ℝ :=
  (μ q:ℝ) / q.totient * ramanujan q a

/-- Separate a complete-period difference from the product of one-point terms. -/
noncomputable def unitTerm (a b h t u v : ℕ) : ℝ :=
  t * ramanujan t h / (t.totient:ℝ)^3 *
    ((μ (u.lcm v) : ℝ) / (u.lcm v).totient) * atom u a * atom v b

/-- Reduced residues at a single shared prime. -/
def sharedPrimeLaw : Prop :=
  ∀ a b h, compatible a b h → ∀ p : ℕ, p.Prime →
    unitProduct a b h p p = unitTerm a b h p 1 1 + unitTerm a b h 1 p p

/-- The entire identity for squarefree moduli, including modulus one. -/
def unitProductLaw : Prop :=
  ∀ a b h, compatible a b h → ∀ r s : ℕ, Squarefree r → Squarefree s →
    unitProduct a b h r s =
      ∑ t ∈ (r.gcd s).divisors, unitTerm a b h t (r/t) (s/t)

end RokickiConstant.MarkedMoments.Lag
