/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ErdosResidueTargets
import Mathlib.Data.Nat.Dist

/-! # Residue strings with short internal spans and rational weighted sum -/

open Filter
namespace RokickiConstant.GapCarry
open ErdosResidueTargets

/-- On every interval of at most n indices beginning at n, span distortion
is eventually at most an arbitrarily small multiple of the given scale. -/
def preservesLocalSpans (x w : ℕ → ℕ) : Prop :=
  ∀ K : ℕ, ∀ᶠ n in atTop, ∀ j ≤ n,
    K * Nat.dist (x (n+j) - x n) (p (n+j) - p n) ≤ w n

/-- One rational-sum replacement simultaneously preserves every fixed-modulus
residue word eventually and preserves internal spans at any prescribed
monotone diverging scale. -/
def rationalShortStringModel : Prop :=
  ∀ (N : ℕ) (w : ℕ → ℕ), Monotone w → Tendsto w atTop atTop →
    ∃ (q : ℚ) (x : ℕ → ℕ), preserves x 4 N ∧ hasValue x q ∧ (∀ n, p n ≤ x n) ∧
      (∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, x n ≡ p n [MOD m]) ∧
      preservesLocalSpans x w

end RokickiConstant.GapCarry
