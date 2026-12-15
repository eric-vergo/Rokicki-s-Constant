/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagErrorTargets
import research.PrimeLagSquareTargets

/-! # A one-sided divisor window at a prime anchor -/

open Finset Filter Real
namespace RokickiConstant.MarkedMoments.Lag

/-- The bit selects the side of a prime p. For subtraction we require a ≤ p. -/
def offset (right : Bool) (p a : ℕ) := if right then p+a else p-a

/-- Both displaced points must stay inside the physical test interval. -/
def jointCount (Y Z a b d e : ℕ) (right : Bool) :=
  #{p ∈ intervalPrimes Y Z | offset right p a ∈ Ico Y Z ∧
    offset right p b ∈ Ico Y Z ∧ d ∣ offset right p a ∧ e ∣ offset right p b}

/-- One residue count, with the two interval boundaries included in the cost. -/
def jointCountLaw : Prop :=
  ∀ Y Z H a b d e : ℕ, ∀ E : ℝ, ∀ right : Bool,
    0 < d → 0 < e → d.lcm e < Y → H ≤ Y → a ≤ H → b ≤ H →
    0 ≤ E → primeDiscrepancy Y Z (d.lcm e) E →
    |(jointCount Y Z a b d e right:ℝ) -
      (intervalPrimes Y Z).card * jointDensity a b (Nat.dist a b) d e| ≤ E + 2 * H

/-- The physical test excludes the anchor in both directions. -/
noncomputable def side (n H R : ℕ) (right : Bool) (p : ℕ) :=
  let Y := oddPrime n
  let Z := oddPrime (2*n)
  ∑ a ∈ Ioc 0 H, turnRe a *
    divisorTest R 1 Y Z (testScale Y Z) (offset right p a)

/-- Uniformity includes all one-sided subwindows down to the empty window. -/
def sideSquareLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
    ∀ R : ℕ, 0 < R → R ≤ ⌊(n:ℝ)^((1:ℝ)/6)⌋₊ →
    ∀ H : ℕ, H ≤ lagWidth n d → ∀ right : Bool,
      ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)), side n H R right p ^ 2 ≤
        C * d^2 * n

end RokickiConstant.MarkedMoments.Lag
