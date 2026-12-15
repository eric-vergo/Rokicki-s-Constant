/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticeRectangle
import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # A rationality pattern at all integer bases on one replacement -/

open Filter Real
namespace RokickiConstant.GapModel
namespace Channel

noncomputable def total (x : ℕ → ℕ) (b : ℕ) : ℝ := ∑' i, Box.entry b x i

/-- Shell density zero, with no common logarithmic bound on the number of edits. -/
def admissible (M N : ℕ) (x : ℕ → ℕ) : Prop :=
  StrictMono x ∧ (∀ i ≤ N, x i = primes i) ∧ (∀ i, primes i ≤ x i) ∧
    (∀ i, x i ≡ primes i [MOD M]) ∧ (∀ i, x i ≡ primes i [MOD 4]) ∧
    reading x = Real.rokickiConstant ∧ Box.stable x ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ((x i:ℝ)-primes i)*log (log i) ≤ ε*log i) ∧
    primeEditsNegligible x ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (edits x primes n:ℝ) ≤ ε*n) ∧
    ∀ b : ℕ, 2 ≤ b → Summable (Box.entry b x)

/-- Index by the base itself. Only bases at least two are used. -/
def profile (A : Set ℕ) (K : Subfield ℝ) (x : ℕ → ℕ) : Prop :=
  (∀ b : ℕ, 2 ≤ b → b ∈ A → ∃ q : ℚ, HasSum (Box.entry b x) q ∧ Box.offGrid b q) ∧
    AlgebraicIndepOn K (total x) {b | 2 ≤ b ∧ b ∉ A}

def patternLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∀ (A : Set ℕ) (T : Set ℝ), T.Countable →
    ∃ x : ℕ → ℕ, admissible M N x ∧ containsReadings (sourceField T) x ∧
      profile A (sourceField T).toSubfield x ∧
      (∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime)

abbrev Code := ℕ → ℕ → ℕ

/-- Earlier rows of the code determine each sum. Its own row can sweep
a nondegenerate interval for any choice of the earlier rows. -/
def triangularLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ X : Code → ℕ → ℕ, (∀ d, admissible M N (X d)) ∧
    (∀ b : ℕ, 2 ≤ b → ∀ d e, (∀ k ≤ b, d k = e k) → total (X d) b = total (X e) b) ∧
    ∀ b : ℕ, 2 ≤ b → ∀ d, ∃ l r : ℝ, l < r ∧ ∀ y ∈ Set.Icc l r,
      ∃ u : ℕ → ℕ, total (X (Function.update d b u)) b = y

end Channel

end RokickiConstant.GapModel
