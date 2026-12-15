/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchDyadicTargets

/-! # Rank-lag mismatches after a nonconstant rational affine transformation -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template

noncomputable def count (y : ℝ) (b n h a : ℕ) : ℕ :=
  #{i ∈ Ico b (b+n-h) | fractionalBit y i = a ∧ fractionalBit y (i+h) = 1-(a:ℤ)}

def floorLaw : Prop :=
  ∀ X : ℝ, ∀ P : ℕ, ∀ j : ℤ,
    let Y := (2:ℝ)^P*X-2*j
    (2:ℝ)^P * |Y-X| < 1 → ⌊X⌋ = ⌊Y⌋

def relation (y : ℝ) (M u : ℤ) (s t P h : ℕ) : Prop :=
  (M:ℝ)*(2^h-1)*y = 2^s*(2^P-1)*rokickiConstant + u/(2:ℝ)^t

def bufferLaw : Prop :=
  ∀ y : ℝ, ∀ M u : ℤ, ∀ s t P h i L : ℕ, relation y M u s t P h → t ≤ i →
    2^(P+1)*M.natAbs < 2^L →
    (∀ j ∈ Ico i (i+L), fractionalBit y j = fractionalBit y (j+h)) →
    rokickiDigit (i+s) = rokickiDigit (i+s+P)

def chargeLaw : Prop :=
  ∀ y : ℝ, ∀ M u : ℤ, ∀ s t P h n L : ℕ, relation y M u s t P h → t ≤ n →
    2^(P+1)*M.natAbs < 2^L → ∀ a : ℕ, a ≤ 1 →
    directed n n P 0 ≤ s+L+h+L*(2*count y n n h a + h)

def relationLaw : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ y : ℝ, ∀ M u : ℤ, ∀ s t P h L : ℕ, relation y M u s t P h →
      M ≠ 0 → 0 < P → 0 < h → t ≤ n → 2^(P+1)*M.natAbs < 2^L →
      ((s+h+L:ℕ):ℝ) ≤ (log n)^A → ∀ a : ℕ, a ≤ 1 →
      exp (κ * sqrt (log n)) ≤ (count y n n h a : ℝ)

def orbitLaw : Prop :=
  ∀ p r : ℤ, ∀ q m : ℕ, p ≠ 0 → 0 < q → 0 < m →
    let y := (p:ℝ)/q*rokickiConstant + r/(m:ℝ)
    ∃ K s t : ℕ, 0 < K ∧ ∀ h : ℕ, 0 < h →
      ∃ M u : ℤ, relation y M u s t (K*h) h ∧ M ≠ 0 ∧ M.natAbs ≤ q*2^(K*h)

def affineLaw : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ p r : ℤ, ∀ q m : ℕ, p ≠ 0 → 0 < q → 0 < m →
    let y := (p:ℝ)/q*rokickiConstant + r/(m:ℝ)
    ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 0 < h → (h:ℝ) ≤ (log n)^A →
      ∀ a : ℕ, a ≤ 1 → exp (κ * sqrt (log n)) ≤ (count y n n h a : ℝ)

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
