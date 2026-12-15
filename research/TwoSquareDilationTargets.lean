/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.TwoSquareDoubling

/-! # Dyadic dilates and bounded readings of the order of two -/

open Finset
namespace RokickiConstant.TwoSquare

/-- The dyadic dilates of the exact counting function are linearly
independent over the reals modulo bounded functions. -/
def dilationLaw : Prop :=
  ∀ (h : ℕ) (a : ℕ → ℝ) (C : ℝ),
    (∀ n : ℕ, |∑ i ∈ range (h+1), a i * B (2^i*n)| ≤ C) →
    ∀ i ≤ h, a i = 0

noncomputable def bin (h k : ℕ) : ℕ := min h (padicValNat 2 (Nat.sumTwoSq k))

/-- All bins, including the last one aggregating valuations ≥ h, are allowed. -/
def binDigitLaw : Prop :=
  ∀ (b h : ℕ) (g : ℕ → ℕ), 2 ≤ b → (∀ i ≤ h, g i < b) →
    (∃ i ≤ h, ∃ j ≤ h, g i ≠ g j) →
    Irrational (∑' k : ℕ, (g (bin h k) : ℝ) / b^(k+1))

def twoModFourLaw : Prop :=
  ∀ b : ℕ, 2 ≤ b → Irrational (∑' k : ℕ,
    (if Nat.sumTwoSq k % 4 = 2 then 1 else 0 : ℝ) / b^(k+1))

end RokickiConstant.TwoSquare
