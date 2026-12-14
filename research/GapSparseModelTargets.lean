/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.Defs
import RokickiConstant.General.ErdosMultiscaleCountermodel

/-! # Sparse integer substitutes and exact binary readings -/

open Filter Finset
namespace RokickiConstant.GapModel

noncomputable def primes := Nat.nth Nat.Prime

def step (x : ℕ → ℕ) (n : ℕ) : ℕ := x (n+1) - x n

/-- The reading skips index zero, as for the original prime sequence. -/
noncomputable def reading (x : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (if x (k+1) % 4 = 3 then (1 : ℝ) else 0) / 2^(k+1)

def model (M N : ℕ) (h x : ℕ → ℕ) (y : ℝ) : Prop :=
  StrictMono x ∧ (∀ n < N, x n = primes n) ∧ (∀ n, x n ≡ primes n [MOD M]) ∧
  (∀ n, primes n ≤ x n ∧ x n ≤ primes n + h n) ∧
  (∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, x n ≡ primes n [MOD m]) ∧
  HasSum (fun n : ℕ ↦ (x n : ℝ) / 2^(n+1)) y

/-- The exact binary reading is compatible with a rational weighted sum of the entries. -/
def rationalReadingLaw : Prop :=
  ∀ (M N : ℕ) (h : ℕ → ℕ), 0 < M → Tendsto h atTop atTop →
    ∃ (q : ℚ) (x : ℕ → ℕ), model M N h x q ∧ reading x = Real.rokickiConstant

noncomputable def edits (x y : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Ico n (2*n)).filter fun i ↦ x i ≠ y i).card

/-- The stronger sparse target. Both directions of bounded-gap preservation are required. -/
def sparseModelLaw : Prop :=
  ∀ (M N : ℕ) (h : ℕ → ℕ), 0 < M → Tendsto h atTop atTop →
  ∃ (H : ℕ → ℕ) (C a b : ℝ) (n₀ : ℕ),
    H ≤ h ∧ Monotone H ∧ Tendsto H atTop atTop ∧
    (∀ᶠ n in atTop, H (2*n) ≤ 2*H n ∧ (H n : ℝ)^2 ≤ Real.log (n+2)) ∧
    0 < C ∧ a < b ∧ ∀ y ∈ Set.Icc a b, ∃ x : ℕ → ℕ, model M N H x y ∧
      (∀ D : ℕ, ∀ᶠ n in atTop, step x n ≤ D ∨ step primes n ≤ D → step x n = step primes n) ∧
      ∀ n ≥ n₀, ((edits x primes n : ℝ) + edits (step x) (step primes) n) *
        Real.log (H n) ≤ C*n

end RokickiConstant.GapModel
