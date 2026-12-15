/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPackTargets

/-! # A common odd divisor and bounds for all exceptional thresholds -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

def badAt (n : ℕ) (K : ℝ) (d : ℕ) : Prop :=
  ∃ a : ℕ, a ≤ 1 ∧ (d:ℝ) * lagCount n d a ≤ K*n

def badCoreLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ D : ℕ, 1 ≤ D → ((2*D:ℕ):ℝ) ≤ (log n)^A → ∀ K : ℝ, 0 ≤ K →
    ∀ S : Finset ℕ, S.Nonempty → S ⊆ Icc D (2*D) → (∀ d ∈ S, badAt n K d) →
      ∃ g : ℕ, core S g ∧ g ≤ 2*D ∧ (S.card:ℝ) ≤ C*K*((max 1 g:ℕ):ℝ)^ε

def commonLaw : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ D : ℕ, 1 ≤ D → ((2*D:ℕ):ℝ) ≤ (log n)^A →
      ∃ g : ℕ, 0 < g ∧ ∀ d ∈ Icc D (2*D), badAt n K d → ∃ j : ℕ, d = (2*j+1)*g

def prefixQuantileLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ N : ℕ in atTop,
    ∀ D : ℕ, (D:ℝ) ≤ (log N)^A → ∀ S : Finset ℕ, S.Nonempty → S ⊆ Icc 1 D →
      ∃ d ∈ S, ∀ a : ℕ, a ≤ 1 →
        c * ((S.card:ℝ)/D)^(1+ε) * N ≤
          (#{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} : ℝ)

end RokickiConstant.MarkedMoments.Lag.Packing
