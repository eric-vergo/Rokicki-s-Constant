/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstantPNT.LeastNonresidue

/-! # Sharp prediction error for an arbitrary fixed modulus -/

open Filter Topology Real
namespace RokickiConstant.PNT.ModulusTargets

/-- Fraction of eligible prime moduli below X at which the residue-class rule is wrong. -/
noncomputable def disagreement (m : ℕ) (G : ℕ → Prop) (X : ℕ) : ℝ :=
  (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
    (G (p % m) ↔ ¬leastNonresidue p % 4 = 3)) X : ℝ) /
    primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X

/-- The modulus reveals the signs of exactly the first N consecutive odd primes before its first
missing sign. When four does not divide m the first sign is already undetermined. -/
def firstMissing (m N : ℕ) : Prop :=
  (¬4 ∣ m ∧ N = 0) ∨ (4 ∣ m ∧ (∀ k < N, oddPrime k ∣ m) ∧ ¬oddPrime N ∣ m)

/-- A sharp lower bound for all fixed residue rules and convergence to it for an attaining rule. -/
def sharp (m : ℕ) (e : ℝ) : Prop :=
  (∀ G : ℕ → Prop, ∀ b < e, ∀ᶠ X in atTop, b < disagreement m G X) ∧
    ∃ G : ℕ → Prop, Tendsto (disagreement m G) atTop (𝓝 e)

/-- Unique initial length and exact error determined by it for every positive modulus. -/
def classification : Prop := ∀ m : ℕ, 0 < m →
  (∃! N : ℕ, firstMissing m N) ∧ ∀ N : ℕ, firstMissing m N →
    sharp m ((1 / 2) ^ N * min (binaryTail rokickiDigit N) (1 - binaryTail rokickiDigit N))

end RokickiConstant.PNT.ModulusTargets
