/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateTargets

/-! # Binary changes after subtracting a nonconstant rational template -/

open Finset Real Filter
namespace RokickiConstant.MarkedMoments.Lag.Template
open Stammer

/-- The fractional digit with index zero immediately after the binary point. -/
noncomputable def fractionalBit (x : ℝ) (i : ℕ) : ℤ :=
  ⌊(2:ℝ)^(i+1)*x⌋ % 2

/-- Count changes with the first index in the stated interval. -/
noncomputable def changes (x : ℝ) (l r : ℕ) : ℕ :=
  #{i ∈ Ico l r | fractionalBit x i ≠ fractionalBit x (i+1)}

/-- A change can account for at most P+1 mismatches. -/
def finiteChangeLaw : Prop :=
  ∀ (n P t q : ℕ) (u : ℤ), 0 < P → t ≤ n → 0 < q → 2^P ≡ 1 [MOD q] →
    ¬ q ∣ u.natAbs →
      errors n (rootGridDigit u (2^t*q)) ≤
        (P+1) * changes (rokickiConstant - u / ((2:ℝ)^t*q)) n (2*n+P)

def changeLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, 0 < P → (P:ℝ) ≤ (log n)^A →
      ∀ (u : ℤ) (t q : ℕ), t ≤ n → 0 < q → 2^P ≡ 1 [MOD q] → ¬ q ∣ u.natAbs →
        c*n ≤ (P:ℝ)^(2+ε) * changes (rokickiConstant - u / ((2:ℝ)^t*q)) n (2*n+P)

/-- Both digits of each counted pair belong to the first N fractional places. -/
def positiveChanges (x : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c*N ≤ changes x 0 (N-1)

def fixedChangeLaw : Prop :=
  (∀ (u : ℤ) (t q : ℕ), 0 < q → q.Coprime 2 → ¬ q ∣ u.natAbs →
    positiveChanges (rokickiConstant - u / ((2:ℝ)^t*q))) ∧
    positiveChanges (rokickiConstant - 1/3)

end RokickiConstant.MarkedMoments.Lag.Template
