/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PeriodicRunGrowthTargets

/-! # Coverage of the modular and periodic-word tests for cross-base relations -/

namespace RokickiConstant.CrossBase

/-- The positive orbit required of a coefficient of the sparse value. -/
def admitsSparseOrbit (k m : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ a < m ∧ ∀ j : ℕ, ((2 ^ k) ^ j * a % m) * (2 ^ k - 1) ≤ m

/-- The coefficient with `L` digits all equal to one in base `2 ^ k`. -/
def repunitCoefficient (k L : ℕ) : ℕ := ((2 ^ k) ^ L - 1) / (2 ^ k - 1)

/-- Scaling a sparse periodic tail of period `T` by this factor puts it on the binary
period-`T` grid. -/
def periodicMultiplier (k T : ℕ) : ℕ := ((2 ^ k) ^ T - 1) / (2 ^ T - 1)

/-- Exact test for the periodic multiplier to divide a repunit coefficient. -/
def repunitDivisibility : Prop :=
  ∀ k L T : ℕ, 2 ≤ k → 0 < L → 0 < T →
    (periodicMultiplier k T ∣ repunitCoefficient k L ↔
      T ∣ L ∧ 2 ^ k - 1 ∣ (2 ^ T - 1) * (L / T))

/-- Arbitrarily large prime lengths give coefficients with a positive sparse orbit and
with no periodic multiplier as divisor. -/
def repunitSurvivors : Prop :=
  ∀ k L : ℕ, 2 ≤ k → L.Prime → 2 ^ k - 1 < L →
    admitsSparseOrbit k (repunitCoefficient k L) ∧
      ∀ T : ℕ, 0 < T → ¬periodicMultiplier k T ∣ repunitCoefficient k L

/-- In base four the first odd coefficient which passes the orbit test and is divisible
by neither three nor five is 341. -/
def firstSurvivorFour : Prop :=
  IsLeast {m : ℕ | Odd m ∧ ¬3 ∣ m ∧ ¬5 ∣ m ∧ admitsSparseOrbit 2 m} 341


/-- Testing two successive scales in base four forces 31 to divide the binary coefficient
when 341 is the odd part of the sparse coefficient. -/
def coefficient341Obstruction : Prop :=
  ∀ v : ℕ, ∀ A B : ℤ, B ≠ 0 → relation 2 v 341 A B → (31 : ℤ) ∣ B

/-- The residues modulo 31 whose five-bit expansion has exactly three ones. -/
def threeOnesResidues : Finset ℤ := {7, 11, 13, 14, 19, 21, 22, 25, 26, 28}

/-- With 341 as the odd part of the sparse coefficient, three times the integer intercept is
a residue modulo 31 with exactly three ones among its five bits. In particular 31 does not
divide the intercept. -/
def coefficient341InterceptObstruction : Prop :=
  ∀ v : ℕ, ∀ A B : ℤ, B ≠ 0 → relation 2 v 341 A B → 3 * A % 31 ∈ threeOnesResidues

/-- For a large prime length, some prime dividing the binary period denominator of the
first sparse orbit must also divide the coefficient of the binary value. -/
def repunitBinaryCoefficientObstruction : Prop :=
  ∀ k L v : ℕ, 2 ≤ k → L.Prime → 2 ^ k - 1 < L → ∀ A B : ℤ, B ≠ 0 →
    relation k v (repunitCoefficient k L) A B → 1 < Nat.gcd B.natAbs (2 ^ L - 1)

end RokickiConstant.CrossBase
