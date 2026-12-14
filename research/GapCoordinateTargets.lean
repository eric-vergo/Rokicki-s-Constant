/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapModelDigits

/-! # Exact and dyadic comparison of individual bit coordinates -/

open Filter
namespace RokickiConstant.GapModel

def bit (x : ℕ → ℕ) (j k : ℕ) : ℕ := x (k+1) / 2^j % 2

noncomputable def coordinate (x : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∑' k : ℕ, (bit x j k : ℝ) / 2^(k+1)

/-- Eventual agreement with the primes at each fixed binary precision. -/
def agrees (x : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in atTop, x n ≡ primes n [MOD 2^k]

def coordinateLaw : Prop :=
  ∀ (K N : ℕ) (h : ℕ → ℕ), Tendsto h atTop atTop →
    ∃ (q : ℚ) (x : ℕ → ℕ), model (2^K) (N+1) h x q ∧ x 0 = 2 ∧
      (∀ j < K, coordinate x j = Real.primeBitCoordinate j) ∧
      ∀ j, ∃ (z : ℤ) (d : ℕ), coordinate x j = Real.primeBitCoordinate j + (z : ℝ) / 2^d

/-- Equality of the entire family determines the sequence in this model class. -/
def coordinateRecoveryLaw : Prop :=
  ∀ x y : ℕ → ℕ, agrees x → agrees y → x 0 = y 0 → coordinate x = coordinate y → x = y

end RokickiConstant.GapModel
