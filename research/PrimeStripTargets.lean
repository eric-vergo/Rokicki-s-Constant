/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SeparatedCollision
import Mathlib.NumberTheory.Chebyshev

/-! # Short odd-prime intervals and the obstruction from skipping primes -/

open Real Filter Topology Finset

namespace RokickiConstant.GapWords

/-- A retained start fits its next 2j successors within the short strip. -/
def shortStrip (j m : ℕ) : Prop :=
  oddPrime (m + 2 * j) ≤ oddPrime m + j ^ 3

/-- Count ordered pairs with disjoint height strips of width j³. -/
noncomputable def stripPairs (j : ℕ) (S : Finset ℕ) (R : ℕ → ℕ → Prop) : ℝ := by
  classical
  exact ∑ m ∈ S, ((S.filter fun n ↦ R m n ∧
    (oddPrime m + j ^ 3 < oddPrime n ∨ oddPrime n + j ^ 3 < oddPrime m)).card : ℝ)

/-- Match every coordinate of the two consecutive odd-prime words. -/
def exactMatch (j m n : ℕ) : Prop :=
  block (fun i ↦ (rokickiDigit i : Bit)) j m = block (fun i ↦ (rokickiDigit i : Bit)) j n

/-- A relaxation allowing any j−1 matching successors from the short intervals.
The starts themselves must match. -/
def skippedMatch (j m n : ℕ) : Prop :=
  oddPrime m % 4 = oddPrime n % 4 ∧
  ∃ A B : Finset ℕ, A ⊆ Ioc (oddPrime m) (oddPrime m + j ^ 3) ∧
    B ⊆ Ioc (oddPrime n) (oddPrime n + j ^ 3) ∧
    ∃ (hA : A.card = j - 1) (hB : B.card = j - 1),
    (∀ p ∈ A, Nat.Prime p) ∧ (∀ p ∈ B, Nat.Prime p) ∧
    ∀ i : Fin (j - 1), (A.orderEmbOfFin hA i) % 4 =
      (B.orderEmbOfFin hB i) % 4

/-- Retain almost all starts and compare only disjoint, short height strips. -/
def stripDyadic (R : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ S : ℕ → Finset ℕ, (∀ j, S j ⊆ range (2 ^ j)) ∧
    (∀ j, ∀ m ∈ S j, shortStrip j m) ∧
    Tendsto (fun j ↦ ((2 : ℝ) ^ j - (S j).card) / 2 ^ j) atTop (𝓝 0) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ j : ℕ in atTop, stripPairs j (S j) (R j) ≤ 2 ^ j * exp (c * j)

/-- The height-strip condition with consecutive primes is exact for the
trimmed dyadic criterion. The relaxation permitting skipped primes fails. -/
def primeStripLaw : Prop :=
  (stripDyadic exactMatch ↔ trimmedDyadic (fun i ↦ (rokickiDigit i : Bit))) ∧
    (stripDyadic exactMatch → rokickiConstant.IsNormal 2) ∧ ¬stripDyadic skippedMatch

end RokickiConstant.GapWords
