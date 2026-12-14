/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.DyadicLeastValuesTargets

/-! # Quadratic marginals for actual even-power eligibility -/

open Erdos980 RokickiConstant.RelativePrimeDensity
namespace RokickiConstant.EvenSquares

/-- Prime moduli admitting all bth roots of unity and a bth root of two. -/
def eligible (b P : ℕ) : Prop :=
  P.Prime ∧ P % b = 1 ∧ ∃ x : ZMod P, x ^ b = 2

/-- A test is new unless it is forced or copies an earlier sign. Among the divisors of b
congruent to three modulo four, only the first can supply the sign of minus one. -/
def fresh (b q : ℕ) : Prop :=
  q.Prime ∧ q ≠ 2 ∧ (¬ q ∣ b ∨
    (¬ 4 ∣ b ∧ q % 4 = 3 ∧ ∀ r < q, r.Prime → r ∣ b → r % 4 ≠ 3))

/-- The odd divisors of b have their signs fixed by reciprocity. The sign of minus one,
when not fixed, and all signs at odd primes outside b are independent and fair. -/
def signLaw (b : ℕ) : Prop :=
  (∀ P, eligible b P → ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ b →
    (IsSquare (q : ZMod P) ↔ q % 4 = 1 ∨ P % 4 = 1)) ∧
  (∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) → ∀ B : ℕ → Prop, ∀ ε : Bool,
    (4 ∣ b → ε = true) →
    HasDensity (eligible b) (fun P ↦ (P % 4 = 1 ↔ ε = true) ∧
      ∀ q ∈ S, IsSquare (q : ZMod P) ↔ B q)
      ((1 / 2 : ℝ) ^ (S.card + if 4 ∣ b then 0 else 1)))

/-- Probability of a class-three least nonsquare read from the subsequence of fresh tests. -/
noncomputable def classMass (b : ℕ) : ℝ :=
  ∑' n : ℕ, if Nat.nth (fresh b) n % 4 = 3 then (1 / 2 : ℝ) ^ (n + 1) else 0

/-- The genuine least nonsquare is supported exactly on the new tests. Its first
binary digit gives a strict comparison with one half. -/
def leastLaw (b : ℕ) : Prop :=
  (∀ P, eligible b P → fresh b (leastKthPowerNonresidue 2 P)) ∧
  (∀ n, HasDensity (eligible b) (fun P ↦ leastKthPowerNonresidue 2 P = Nat.nth (fresh b) n)
    ((1 / 2 : ℝ) ^ (n + 1))) ∧
  HasDensity (eligible b) DyadicNonresidue.classThree (classMass b) ∧
  (1 / 2 < classMass b ↔ Nat.nth (fresh b) 0 % 4 = 3) ∧
  (classMass b < 1 / 2 ↔ Nat.nth (fresh b) 0 % 4 = 1)

/-- Radix two restricts to primes where two is a square. Its fresh tests are all odd primes. -/
def quadraticCase : Prop :=
  signLaw 2 ∧ leastLaw 2 ∧ classMass 2 = Real.rokickiConstant

/-- All larger even radices, including multiples of eight. -/
def higherEvenLaw : Prop :=
  ∀ b : ℕ, 2 < b → Even b → signLaw b ∧ leastLaw b

end RokickiConstant.EvenSquares
